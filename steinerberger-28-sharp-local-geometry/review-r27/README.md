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


## Further uniform rigidity and radial envelope delta

Five more exact sources compiled strictly by author and separately independently from source, incrementing the total new modules to 17. All eight new uniform checkpoints and one radial-envelope checkpoint standard only. The updated combined radial receipt also repeats the earlier five radial modules.

```
6307b26cca03a3196239b764a0ec10193a98d479d02a5967a0db16c1e96a75af  OutwardProfileLipschitz.lean
448f967d2a22ba3728715d6ffd84a45741461d60afe485f1de708645c607ea7b  SharpLipschitzL2Lower.lean
2b6b13d9d8de0775f9a70a180f89104805cd8e79d2c2b149bd67edeffa0c5f18  OutwardAmbientUniformResidual.lean
e744a15dacbcdc58477b8122e31a4001595f4e62247bcf71cadeb1ee73af1f66  SharpAsymptoticProfileUniform.lean
7720e217e83b9a2cc5bb7076c477ad348f4e14bee504d39b2351f3d187bf0e76  SharpRadialCostEnvelope.lean
```

[r27-uniform-neutral.log](r27-uniform-neutral.log) SHA-256 1ad26a05b45d89fa8c8efdf68296eb43d65fe5561d9264cbd3b4b827c9af9b80; [r27-radial-envelope-neutral.log](r27-radial-envelope-neutral.log) SHA-256 e5759c8b1b23b67f0925983379c8df6361a6d51fd69cd84a4587822522dcec76.


## Full local profile and classical real-power identity delta

Seven further exact modules independently strict source-copy replay passed (six full-profile modules, one classical moment module), using previous independently replayed R27 profile prerequisite and R26 cold prefix. All eleven printed endpoints standard only.

```
6bf1a700fb2cae56aa98bf053f7a0b7353c8072b7cc72dc82207757b86409709  SharpAsymptoticMomentSaturation.lean
cad7f3eabac4c494beb7a3c7013bf1e7b1dfab9e8d4da465f43285f3d786a4c1  OutwardAmbientDiskEnergy.lean
cdffd4d50cd05f78354cf0c0d62677d68e74fb747884489eecac318642920937  SharpAsymptoticAnnulusRigidity.lean
9d7fea2816a27a5db3941473ebb9fb75d7f94c58e9994fdf051e560b9f0297db  SharpLipschitzAnnulusLower.lean
441213ec63a334a5346fe32e079a7537407a18169a80d153d319b5f0dbbf90d1  OutwardSphereProfileLipschitz.lean
f60a5e354d6d2fd7caef91195e5b6fe081d91b506dbd7e80de851320ccd36da9  SharpAsymptoticFullProfile.lean
58d789d96cb61bacc486d4b51842ed31c9b28bac4afc2ec9cbf1db60fea39dc7  SharpRealBallRadialMoment.lean
```

[neutral-replay-fullprofile.log](neutral-replay-fullprofile.log) SHA-256 45e7dce28f696abf98cb8ad82c213ab66e2620fc8505c0965a1c03e5ebeb288e; [SharpRealBallRadialMoment.neutral.log](SharpRealBallRadialMoment.neutral.log) SHA-256 9792b04fb4c4fb9eca5325f028537247187564a96b5c66074372a8133c668b5f.


Final unconditional axis-selection and matching-formula endpoint [SharpFullProfileEndpoint.lean](../SharpFullProfileEndpoint.lean) SHA-256 001c3f83c490057a3ea6279c4627343e57c9873aa5082e55fc01297defd5396e; [independent strict log](SharpFullProfileEndpoint.neutral.log), two standard axioms checkpoints. Total 128 project modules, 25 new R27 modules. Not a new all-128 cold replay.
