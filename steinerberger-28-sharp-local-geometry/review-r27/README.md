# R27 exact source verification (2026-12-24)

The seven rigidity modules and five radial-cost modules were authored separately and independently compiled from fresh copies against the pinned R26 source-built 103-module prefix. Strict Lean warning-as-error passed in each case. All 27 printed axiom checkpoints only propext, Classical.choice, Quot.sound. No new project source was reused as an olean for the independent delta. Earlier 103-prefix cold check is recorded under review-r26/cold-replay. This is a new-module delta replay, not a cold replay of all 115 project modules.

Source hashes (also in updated root package SHA256SUMS):

```
f99817b13cd6daa2bfe108f594546e50935145a667ced58907764e2321190560  OutwardRadialResidual.lean
bb1360947a055eba1dd2a02904211798d452983b88992c423cd311c1f635fba7  OutwardAngularResidual.lean
e3012fb427d9ce66138b1ac05a2ec2286a3435b38e1736ff262a1f9fc8da5ae9  OutwardProductResidual.lean
b571ccd1f5280c2a29b4a2019b417d83407c6f3c0b92718cf4b47b22941d6d38  OutwardCanonicalAxis.lean
f218d533e174ac1713537a175872d0fcab3c87cff8f2479cdde3bd03211301f2  OutwardAmbientResidual.lean
b73d6785f18abea72a578df70b079ed89ad4f7b47affd5aafaa21881739ee951  SharpVarianceResidualUniform.lean
206e314966edb0a2b448001988880a8c3b8a111beabd045fbeb0100f9e64d591  SharpAsymptoticProfileRigidity.lean
c7dbcfa382b897b31accbb4bd11a7fe835033438b0388deb21e1fb2c50f31ea5  SharpRadialCostExchange.lean
a0e73517f9398795583c1a13ebd7770fc71e9cb25712eed2c6ba59c7064552e1  SharpRawWitnessMomentTransfer.lean
a488a6b7e9110a5ece2c849fc97646b02c83fbe4260949584959887c06f04225  SharpRadialCostHausdorff.lean
91adc448f4a5cdb1d6060eae042ad631738e62af9f3d1154ad8a643a97e1c521  SharpRadialCostOptimal.lean
864fa67baa579f167518a8ffd4d64cfad40da1ed29e2b7f301e30362e8db0452  SharpRadialPowerOptimal.lean
```

Independent logs: [r27-rigidity-neutral.log](r27-rigidity-neutral.log) SHA-256 7455fe26bbde756e163428d9e7e8be4ad17379c61679b0094015a81ab6c3fb28; [r27-radial-neutral-replay.log](r27-radial-neutral-replay.log) SHA-256 8f374dd2242079447becda7b2a30a1dabf1720460e3bee83044ff91c2563910b.

Scope: rigidity is the actual local transverse upper graph L² convergence, and radial costs are unit-volume-scale uniform local lower and universal centered witness. No global optimality or all-body finite-height classification.
