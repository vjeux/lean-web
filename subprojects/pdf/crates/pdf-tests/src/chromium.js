// All text of the document that Chromium's viewer shows, in whose page this runs, once it has loaded it: what somebody gets who selects everything and copies it.
(async () => {
  const { PluginController } = await import("./pdf_viewer_wrapper.js");
  const viewer = document.querySelector("pdf-viewer");
  while (!viewer.documentDimensions) await new Promise((next) => setTimeout(next, 10));
  const controller = PluginController.getInstance();
  controller.selectAll();
  return (await controller.getSelectedText()).selectedText;
})()
