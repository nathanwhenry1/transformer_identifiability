import Mathlib

/-!
# Generic identifiability of attention-only transformers

For L >= 1 layers, k >= 1 heads, sequence length r + 1 with r >= 2, and
d >= max 2 (k * L + 1), almost every parameter tuple is determined among all
parameter tuples of the same architecture by its input-output function, up to
head permutations within each layer. Conversely, those permutations always
preserve the function. This characterizes fibers over generic parameters;
it makes no identifiability assertion about the exceptional null set.

The parameters are merged value/output and query/key matrices (V, A), not their
individual factors. The model uses causal softmax and additive skip connections,
without biases, positional encodings, layer normalization, or feed-forward layers.
The statements assert exact equality on all real inputs, not recovery from a
finite sample or a numerical algorithm.

This module imports only Mathlib. Its two `sorry` proofs are deliberate statement
placeholders for Comparator; Solution imports the completed proofs separately.
-/

set_option autoImplicit false

open MeasureTheory Matrix

namespace TransformerIdentifiability

/-- Column-wise causal softmax: entry `(i, j)` is
`exp (M i j) / ∑_{i' ≤ j} exp (M i' j)` for `i ≤ j`, and `0` otherwise. -/
noncomputable def causalSoftmax {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) :
    Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j =>
    if i ≤ j then Real.exp (M i j) / ∑ i' ∈ Finset.Iic j, Real.exp (M i' j) else 0

/-- Product Lebesgue measure on real matrices, and hence on the parameter space. -/
noncomputable instance {n m : ℕ} : MeasureSpace (Matrix (Fin n) (Fin m) ℝ) :=
  inferInstanceAs (MeasureSpace (Fin n → Fin m → ℝ))

/-- One `k`-head causal attention layer with additive skip connection:
`X ↦ X + ∑_{h} V_h · X · causalSoftmax (Xᵀ · A_h · X)`, where head `h` carries the
pair `W h = (V_h, A_h)`. -/
noncomputable def attnLayerK {k d T : ℕ}
    (W : Fin k → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin T) ℝ) : Matrix (Fin d) (Fin T) ℝ :=
  X + ∑ h : Fin k, (W h).1 * X * causalSoftmax (Xᵀ * (W h).2 * X)

/-- Depth-`L`, `k`-head parameter space: layer `ℓ` carries `k` head pairs `(V, A)`,
so `ParamsK L k d ≅ ((ℝ^{d×d})²)^{L·k}`. -/
abbrev ParamsK (L k d : ℕ) : Type :=
  Fin L → Fin k → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ

/-- The depth-`L`, `k`-head network, by recursion: apply the
first layer's `k`-head `attnLayerK`, then recurse on the remaining layers. -/
noncomputable def transformerK {k d T : ℕ} :
    {L : ℕ} → ParamsK L k d → Matrix (Fin d) (Fin T) ℝ → Matrix (Fin d) (Fin T) ℝ
  | 0, _, X => X
  | _ + 1, θ, X => transformerK (Fin.tail θ) (attnLayerK (θ 0) X)

/-- Sufficient dimension threshold for generic identifiability. -/
def NLayer.KHead.dStar (m k : Nat) : Nat :=
  max 2 (k * m + 1)

/-- Outside a Lebesgue-null set, the input-output function determines all merged
head parameters up to a separate permutation in each layer. -/
theorem identifiability_perm (L k r d : ℕ) (hL : 1 ≤ L) (hk : 1 ≤ k) (hr : 2 ≤ r)
    (hd : NLayer.KHead.dStar L k ≤ d) :
    ∃ N : Set (ParamsK L k d), volume N = 0 ∧
      ∀ θ' ∉ N, ∀ θ : ParamsK L k d,
        (∀ X : Matrix (Fin d) (Fin (r + 1)) ℝ,
          transformerK θ X = transformerK θ' X) →
        ∃ σ : Fin L → Equiv.Perm (Fin k),
          ∀ (ℓ : Fin L) (h : Fin k), θ ℓ h = θ' ℓ (σ ℓ h) := by
  sorry

/-- Head permutations within each layer preserve the network on every input,
including at exceptional parameters and without the dimension bound. -/
theorem transformerK_eq_of_permute {L k d r : ℕ}
    (θ θ' : ParamsK L k d) (σ : Fin L → Equiv.Perm (Fin k))
    (hσ : ∀ (ℓ : Fin L) (h : Fin k), θ ℓ h = θ' ℓ (σ ℓ h))
    (X : Matrix (Fin d) (Fin (r + 1)) ℝ) :
    transformerK θ X = transformerK θ' X := by
  sorry

end TransformerIdentifiability
