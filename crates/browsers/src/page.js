// Asks the server for a question, answers it, and asks for the next one. `answer` is what the comparison's script defines.
(async () => {
  for (;;) {
    const { question } = await (await fetch("/question")).json();
    let said;
    try {
      said = { answer: await answer(question) };
    } catch (error) {
      said = { error: String(error) };
    }
    await fetch("/answer", { method: "POST", body: JSON.stringify(said) });
    // What somebody did stays with a window (HTML §6.4.2), so each question has one of its own then.
    if (typeof act === "function") return location.reload();
  }
})();
