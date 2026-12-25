<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Low odd dimensions: exact scalar certificates using the common angular formula

For the explicit scalar objective in the previously verified middle-odd shell package, this additional Lean source proves the exact stationarity polynomial has a unique zero in (0,1) for the odd dimensions 5, 7, 9, 11. Its exact roots have strict rational brackets of width 10^-8. The proof uses factor identities, exact sign certificates and the earlier generic scalar root theorem, rather than repeating geometry for each low odd dimension.

This is an exact scalar result, a bridge toward a shorter shared ambient-space assembly. The earlier public dedicated low-dimensional results already prove canonical optimizer classification in their concrete models. The new scalar certificate alone is not a new geometric theorem, not a nondegeneracy derivative theorem, and not the unconditional all-dimension assembly. A separately developed actual-geometry adapter remains to be integrated and independently replayed.

Five exact sources independently compiled from source with warnings as errors, no author proof objects. All 20 new endpoint reports are either axiom-free or depend only on propext, Classical.choice, Quot.sound. For exact predecessor identities, see CLOSURE_SHA256SUMS. Run lake update, lake exe cache get, sh replay.sh in a full checkout (Lean 4.33.1 / pinned Mathlib).

AI assistance was used. Mathematical priority and peer review are not asserted. Proof prose CC BY 4.0; Lean source MIT.
