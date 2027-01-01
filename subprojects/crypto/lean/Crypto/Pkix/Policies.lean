import Crypto.Pkix.Certificate

/-!
# Certificate policies in a path

Which policies hold for a path, by the graph of RFC 9618, which takes the place of RFC 5280's tree: "This replacement procedure computes the same policies as in [RFC5280], but one of the outputs is in a
different form" (RFC 9618, 4). A tree can be of a size that grows with each certificate as a power, and the graph has at most one node for each policy at each depth.
-/

namespace Crypto.Pkix

/-- A node: "the valid policy, a set of associated policy qualifiers, and a set of one or more expected policy values" (RFC 9618, 5.2), with the policies of its parents at the depth above, which say
which nodes these are, for "at most one node at depth x" has a policy. -/
structure PolicyNode where
  policy : List Nat
  qualifiers : List Qualifier := []
  expected : List (List Nat)
  parents : List (List Nat) := []
deriving DecidableEq

/-- "A directed acyclic graph of certificate policies": the nodes of each depth, the last depth first. `none` is NULL: "Once the graph is set to NULL, policy processing ceases" (RFC 9618, 5.2). -/
abbrev PolicyGraph := List (List PolicyNode)

/-- "The initial value of the valid_policy_graph is a single node with valid_policy anyPolicy, an empty qualifier_set, and an expected_policy_set with the single value anyPolicy. This node is considered
to be at depth zero" (RFC 9618, 5.2). -/
def PolicyGraph.initial : PolicyGraph := [[{ policy := anyPolicy, expected := [anyPolicy] }]]

/-- "If there is a node in the valid_policy_graph of depth i-1 or less without any child nodes, delete that node. Repeat this step until there are no nodes of depth i-1 or less without children"
(RFC 9618, 5.3, step d 3): from the last depth up, each keeps the parents of what is left below it. A graph whose last depth is empty has nothing left, and is NULL. -/
def pruned (own : PolicyGraph) : Option PolicyGraph :=
  let rec go : PolicyGraph → List PolicyNode → PolicyGraph
    | [], _ => []
    | nodes :: above, below => let kept := nodes.filter fun node => below.any (·.parents.contains node.policy); kept :: go above kept
  match own with
  | [] | [] :: _ => none
  | last :: above => some (last :: go above last)

/-- The nodes of one more certificate below those of a graph (RFC 9618, 5.3, step d). `takesAny` is whether anyPolicy counts in this certificate: "either (a) inhibit_anyPolicy is greater than 0 or (b)
i<n and the certificate is self-issued". -/
def withPolicies (graph : PolicyGraph) (policies : List PolicyInformation) (takesAny : Bool) : Option PolicyGraph :=
  let above := graph.head?.getD []
  let parentsOf (policy : List Nat) : List (List Nat) := (above.filter (·.expected.contains policy)).map (·.policy)
  -- (1): "For each policy P not equal to anyPolicy in the certificate policies extension […]: Let parent_nodes be the nodes at depth i-1 in the valid_policy_graph where P-OID is in the
  -- expected_policy_set. If parent_nodes is not empty, create a child node", and "If there was no match in step (i) and the valid_policy_graph includes a node of depth i-1 with the valid_policy
  -- anyPolicy, generate a child node" below that one.
  let named := (policies.filter (·.policy != anyPolicy)).filterMap fun one =>
    let node (parents : List (List Nat)) : PolicyNode := { policy := one.policy, qualifiers := one.qualifiers, expected := [one.policy], parents }
    match parentsOf one.policy with
    | [] => if above.any (·.policy == anyPolicy) then some (node [anyPolicy]) else none
    | parents => some (node parents)
  -- (2): "For each policy OID P-OID (including anyPolicy) that appears in the expected_policy_set of some node in the valid_policy_graph for depth i-1, if P-OID does not appear as the valid_policy of
  -- some node at depth i, create a single child node".
  let any := match policies.find? (·.policy == anyPolicy) with
    | some one => if takesAny then ((above.flatMap (·.expected)).eraseDups.filter fun policy => !named.any (·.policy == policy)).map fun policy =>
        { policy, qualifiers := one.qualifiers, expected := [policy], parents := parentsOf policy } else []
    | none => []
  pruned ((named ++ any) :: graph)

/-- The mappings of a certificate applied to its nodes, those of the last depth (RFC 9618, 5.4, step b), where `isAllowed` is whether "the policy_mapping variable is greater than 0". `anyQualifiers` are
"the qualifier set of the policy anyPolicy in the certificate policies extension of certificate i". -/
def withMappings (graph : PolicyGraph) (mappings : List (List Nat × List Nat)) (isAllowed : Bool) (anyQualifiers : List Qualifier) : Option PolicyGraph :=
  let issuers := (mappings.map (·.1)).eraseDups
  let subjects (issuer : List Nat) : List (List Nat) := ((mappings.filter (·.1 == issuer)).map (·.2)).eraseDups
  let nodes := graph.head?.getD []
  if isAllowed then
    -- (1): "set expected_policy_set to the set of subjectDomainPolicy values that are specified as equivalent to ID-P by the policy mappings extension".
    let mapped := nodes.map fun node => if issuers.contains node.policy then { node with expected := subjects node.policy } else node
    -- (2): where no node has the policy "but there is a node of depth i with a valid_policy of anyPolicy, then generate a child node of the node of depth i-1 that has a valid_policy of anyPolicy".
    let made := if nodes.any (·.policy == anyPolicy) then (issuers.filter fun issuer => !nodes.any (·.policy == issuer)).map fun issuer =>
        { policy := issuer, qualifiers := anyQualifiers, expected := subjects issuer, parents := [anyPolicy] } else []
    some ((mapped ++ made) :: graph.drop 1)
  -- (3): "delete the node, if any, of depth i in the valid_policy_graph where ID-P is the valid_policy", and then those above that have no child left.
  else pruned ((nodes.filter fun node => !issuers.contains node.policy) :: graph.drop 1)

/-- A policy that holds for a path, with its qualifiers. -/
abbrev PathPolicies := List (List Nat × List Qualifier)

/-- The nodes of the graph with their depth, and what is above and below one of them: "all qualifiers in the node, its ancestors, and descendants" (RFC 9618, 5.5, step g 4 ii). -/
def qualifiersAround (graph : PolicyGraph) (depth : Nat) (policy : List Nat) : List Qualifier :=
  let levels := graph.reverse
  let up := ((levels.take depth).reverse.foldl (fun (wanted, found) nodes =>
    let own := nodes.filter fun node => wanted.contains node.policy
    ((own.flatMap (·.parents)).eraseDups, found ++ own.flatMap (·.qualifiers)))
    (((levels[depth]?).getD []).filter (·.policy == policy) |>.flatMap (·.parents), ([] : List Qualifier))).2
  let down := ((levels.drop (depth + 1)).foldl (fun (wanted, found) nodes =>
    let own := nodes.filter fun node => node.parents.any wanted.contains
    (own.map (·.policy), found ++ own.flatMap (·.qualifiers))) ([policy], ([] : List Qualifier))).2
  let here := (((levels[depth]?).getD []).filter (·.policy == policy)).flatMap (·.qualifiers)
  (up ++ here ++ down).eraseDups

/-- The policies that hold (RFC 9618, 5.5, step g): "the set of policy nodes whose valid_policy is not anyPolicy and whose parent list is a single node with valid_policy of anyPolicy", and the node of the
last depth with anyPolicy if there is one. Then those of the user are taken from them: "Remove any elements of user_constrained_policy_set that do not appear in user-initial-policy-set", and "If anyPolicy
appears in authority_constrained_policy_set with qualifiers AP-Q, for each OID P-OID in user-initial-policy-set that does not appear in user_constrained_policy_set, add P-OID with qualifiers AP-Q". -/
def constrainedPolicies (graph : Option PolicyGraph) (wanted : List (List Nat)) : PathPolicies :=
  match graph with
  | none => []
  | some graph =>
    let levels := graph.reverse
    let named := (levels.mapIdx fun depth nodes => (nodes.filter fun node => node.policy != anyPolicy && node.parents == [anyPolicy]).map fun node => (node.policy, qualifiersAround graph depth node.policy)).flatten
    let any := (graph.head?.getD []).filter (·.policy == anyPolicy) |>.map fun node => (node.policy, qualifiersAround graph (levels.length - 1) node.policy)
    let authority := named ++ any
    if wanted.contains anyPolicy then authority
    else
      let kept := authority.filter (wanted.contains ·.1)
      match any with
      | (_, qualifiers) :: _ => kept ++ (wanted.filter fun policy => !kept.any (·.1 == policy)).map (·, qualifiers)
      | [] => kept

end Crypto.Pkix
