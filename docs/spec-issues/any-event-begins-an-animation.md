# SVG Animations: which events can begin an animation

**In:** [SVG Animations](https://svgwg.org/specs/animations/), "Attributes to control the timing of the animation"; [SMIL Animation](https://www.w3.org/TR/2001/REC-smil-animation-20010904/), 6.1, "Events and event model".

## What the text says

"The list of event-symbols available for a given event-base element is the list of event attributes available for the given element as defined in the Scripting and Interactivity chapter, with the one difference that the leading 'on' is removed from the event name". SMIL Animation leaves the events to the host language.

## The problem

Pages begin animations by events that they raise themselves, for which no event attribute exists.

## What browsers do

`begin="foo"` begins with an event `foo` that a script dispatches to the element, in all three (Chromium 159.0.8154.112, Firefox 162.0.2, WebKit 27.2; `tests/operations/animation.js`, asked on Jan 1 2027).

## What we do

The same: any name that the syntax of a time takes names an event. SVG 2's table of events says the same of events that it doesn't list: "the respective event type is the name to use within SVG's animation elements".

## What we suggest

Say that every event type can be used, and name the event attributes only as examples.
