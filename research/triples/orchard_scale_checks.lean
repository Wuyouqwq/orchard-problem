import triples.orchard_scale_core

namespace OrchardScale
set_option maxHeartbeats 150000000
set_option maxRecDepth 64000

theorem checked211 : frameOK 211 = true := by decide +kernel
#print axioms OrchardScale.checked211

theorem checked214 : frameOK 214 = true := by decide +kernel
#print axioms OrchardScale.checked214

theorem checked217 : frameOK 217 = true := by decide +kernel
#print axioms OrchardScale.checked217

theorem checked220 : frameOK 220 = true := by decide +kernel
#print axioms OrchardScale.checked220

theorem checked223 : frameOK 223 = true := by decide +kernel
#print axioms OrchardScale.checked223

theorem checked226 : frameOK 226 = true := by decide +kernel
#print axioms OrchardScale.checked226

theorem checked229 : frameOK 229 = true := by decide +kernel
#print axioms OrchardScale.checked229

theorem checked232 : frameOK 232 = true := by decide +kernel
#print axioms OrchardScale.checked232

theorem checked235 : frameOK 235 = true := by decide +kernel
#print axioms OrchardScale.checked235

theorem checked238 : frameOK 238 = true := by decide +kernel
#print axioms OrchardScale.checked238

theorem checked241 : frameOK 241 = true := by decide +kernel
#print axioms OrchardScale.checked241

theorem checked244 : frameOK 244 = true := by decide +kernel
#print axioms OrchardScale.checked244

theorem checked247 : frameOK 247 = true := by decide +kernel
#print axioms OrchardScale.checked247

theorem checked250 : frameOK 250 = true := by decide +kernel
#print axioms OrchardScale.checked250

theorem checked253 : frameOK 253 = true := by decide +kernel
#print axioms OrchardScale.checked253

theorem checked256 : frameOK 256 = true := by decide +kernel
#print axioms OrchardScale.checked256

theorem checked259 : frameOK 259 = true := by decide +kernel
#print axioms OrchardScale.checked259

theorem frames_checked : frames.all frameOK = true := by
  simp [frames, checked211, checked214, checked217, checked220, checked223, checked226, checked229, checked232, checked235, checked238, checked241, checked244, checked247, checked250, checked253, checked256, checked259]

end OrchardScale
#print axioms OrchardScale.frames_checked
