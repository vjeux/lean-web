# What becomes of a device that imports a frame of a video

`ask.html` makes a frame of one pixel, gives it to `importExternalTexture()` (WebGPU §6.4), and asks whether the device is still there. `chromium-159.0.8154.112.json` has the answers of Chromium as it is started for WebGPU on SwiftShader (`--enable-unsafe-webgpu --use-webgpu-adapter=swiftshader --use-angle=swiftshader`), `chromium-159.0.8154.112-vulkan.json` those with `--enable-features=Vulkan --use-vulkan=swiftshader` besides, and `firefox-162.0.2.json` those of Firefox, all of Jan 2 2027 on a machine without a graphics card.

Without Vulkan the device is lost: `device.lost` says "destroyed" with the message "Device was destroyed.", and the promise of `popErrorScope()` is rejected with an `OperationError`. WebGPU lets a browser take a device away at any time (§3.5.2), but then the reason is "unknown", for "destroyed" is that of a program which called `destroy()` (§4.4), and `popErrorScope()` gives null (§22.3). Chromium's log has "CreateSharedImage: could not create backing." then. Its GPU process goes on, and gives another adapter.

Our page has no such frame yet, which comes with WebCodecs, so there is nothing of ours to run here. Our steps lose a device that somebody has where a program calls `destroy()`, and nowhere else.
 The commit 197ae769 said that this process ends, which is not so: it was looked at again, second by second. With Vulkan the device goes on, so `crates/browsers` starts Chromium like that. The row `webgpu/frames-without-vulkan` of `docs/disagreements.md` rests on this.
