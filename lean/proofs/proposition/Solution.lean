import Target

open Equiv Equiv.Perm Subgroup

private def reverseIndexSeven (len : ℕ) (hlen : len ≤ 7) (i : Fin 7) : Fin 7 :=
  if hi : i.val < len then ⟨len - 1 - i.val, by omega⟩ else i

private def reverseSeven (len : ℕ) (hlen : len ≤ 7) : Perm (Fin 7) :=
  have hinv : Function.Involutive (reverseIndexSeven len hlen) := by
    intro i
    by_cases hi : i.val < len
    · have hj : len - 1 - i.val < len := by omega
      apply Fin.ext
      simp only [reverseIndexSeven, dite_eq_left hi, dite_eq_left hj]
      omega
    · simp only [reverseIndexSeven, dite_eq_right hi]
  hinv.toPerm (reverseIndexSeven len hlen)

private theorem reversals_generate :
    closure ({reverseSeven 7 (by decide), reverseSeven 4 (by decide),
      reverseSeven 2 (by decide)} : Set (Perm (Fin 7))) = ⊤ := by
  let r₇ := reverseSeven 7 (by decide)
  let r₄ := reverseSeven 4 (by decide)
  let r₂ := reverseSeven 2 (by decide)
  let G := closure ({r₇, r₄, r₂} : Set (Perm (Fin 7)))
  let cycle := r₇ * r₄ * r₂
  change G = ⊤
  have hcycle : cycle = ([0, 4, 2, 5, 1, 3, 6] : List (Fin 7)).formPerm := by
    ext i
    fin_cases i <;> decide
  have hfull_support : cycle.support = Finset.univ := by
    ext i
    simp only [mem_support, Finset.mem_univ, iff_true]
    fin_cases i <;> decide
  have hswap : r₂ = swap (0 : Fin 7) 1 := by
    ext i
    fin_cases i <;> decide
  have hg := closure_prime_cycle_swap (σ := cycle) (τ := r₂)
    (by decide) (by rw [hcycle]; exact List.isCycle_formPerm (by decide) (by decide))
    hfull_support ⟨0, 1, by decide, hswap⟩
  have h₇ : r₇ ∈ G := subset_closure (by simp)
  have h₄ : r₄ ∈ G := subset_closure (by simp)
  have h₂ : r₂ ∈ G := subset_closure (by simp)
  rw [eq_top_iff, ← hg, closure_le]
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl
  · exact mul_mem (mul_mem h₇ h₄) h₂
  · exact h₂

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hproper := (h 7 4 2 (by decide) (by decide) (by decide)).1 (by decide)
  exact hproper reversals_generate
