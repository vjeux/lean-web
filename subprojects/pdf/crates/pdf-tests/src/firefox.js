// Draws files with the pdf.js of Firefox's viewer, in which this runs, with the settings that the viewer has (spec 006 FR17): of each file the first page, ten dots for a unit of it, and the
// colors at the middles of these units, from above.
async (files) => {
  const DOTS = 10;
  const settings = PDFViewerApplicationOptions.getAll(4);
  const said = [];
  for (const [digits, [width, height]] of files) {
    const task = pdfjsLib.getDocument({ ...settings, data: Uint8Array.fromHex(digits) });
    try {
      const page = await (await task.promise).getPage(1);
      const viewport = page.getViewport({ scale: DOTS });
      const canvas = document.createElement("canvas");
      canvas.width = viewport.width;
      canvas.height = viewport.height;
      await page.render({ canvas, viewport }).promise;
      const dots = canvas.getContext("2d").getImageData(0, 0, canvas.width, canvas.height).data;
      const middle = (n) => n * DOTS + DOTS / 2;
      const color = (x, y) => Array.from(dots.subarray(4 * (middle(y) * canvas.width + middle(x)), 4 * (middle(y) * canvas.width + middle(x)) + 3));
      said.push({ colors: Array.from({ length: height }, (_, y) => Array.from({ length: width }, (_, x) => color(x, y))) });
    } catch (error) {
      said.push({ error: String(error) });
    }
    await task.destroy();
  }
  return JSON.stringify(said);
}
