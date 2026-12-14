import Target

def f29f_apB {n : ℕ} (a b : ZMod n) (s : List (ZMod n)) :
    Bool → ℕ → ZMod n → Finset (ZMod n) → Finset (ZMod n) → ZMod n → Bool
  | w, 0, _, _, _, _ => !w
  | true, f + 1, x, v, u, l =>
      decide (a * l + b ∉ u ∧ x + (a * l + b) ∉ v) &&
        f29f_apB a b s false f (x + (a * l + b)) (insert (x + (a * l + b)) v)
          (insert (a * l + b) u) (a * l + b)
  | false, f + 1, x, v, u, _ =>
      s.all (fun d => !decide (d ∉ u ∧ x + d ∉ v) ||
        f29f_apB a b s true f (x + d) (insert (x + d) v) (insert d u) d)

theorem f29f_apB_iff {n : ℕ} (a b : ZMod n) (s : List (ZMod n)) (hs : ∀ d, d ∈ s) :
    ∀ f w x v u l, f29f_apB a b s w f x v u l = true ↔ gordonAffinePolicy a b w f x v u l := by
  intro f
  induction f with
  | zero => intro w x v u l; cases w <;> simp [f29f_apB, gordonAffinePolicy]
  | succ f ih =>
    intro w x v u l
    cases w with
    | true =>
      simp only [f29f_apB, gordonAffinePolicy, gordonLegal, Bool.and_eq_true,
        decide_eq_true_eq, ih]
    | false =>
      simp only [f29f_apB, gordonAffinePolicy, gordonLegal, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, ih]
      constructor
      · intro h d hd
        rcases h d (hs d) with h | h
        · exact absurd hd h
        · exact h
      · intro h d _
        by_cases hd : d ∉ u ∧ x + d ∉ v
        · exact Or.inr (h d hd)
        · exact Or.inl hd

def f29f_st (n : ℕ) : List (ZMod n) := List.map (fun k : ℕ => (k : ZMod n)) (List.range n)

theorem f29f_hs (n : ℕ) [NeZero n] (d : ZMod n) : d ∈ f29f_st n :=
  List.mem_map.mpr ⟨d.val, List.mem_range.mpr (ZMod.val_lt d), ZMod.natCast_zmod_val d⟩

theorem f29f_gen (n : ℕ) [NeZero n] (hn : ¬ (n = 10 ∨ n = 12))
    (hb : (f29f_st n).all (fun a => (f29f_st n).all (fun b =>
      !f29f_apB a b (f29f_st n) false n 0 {0} ∅ 0)) = true) :
    ∀ a b : ZMod n, ¬ gordonAffineWinner n a b := by
  intro a b h
  unfold gordonAffineWinner at h
  simp only [hn, ↓reduceIte] at h
  rw [← f29f_apB_iff a b (f29f_st n) (f29f_hs n)] at h
  have := List.all_eq_true.mp (List.all_eq_true.mp hb a (f29f_hs n a)) b (f29f_hs n b)
  simp [h] at this

theorem f29f_gen2 (n : ℕ) [NeZero n] (hn : n = 10 ∨ n = 12)
    (hb : (f29f_st n).all (fun a => (f29f_st n).all (fun b => (f29f_st n).all (fun o =>
      o == 0 || !f29f_apB a b (f29f_st n) false (n - 1) o {0, o} {o} o))) = true) :
    ∀ a b : ZMod n, ¬ gordonAffineWinner n a b := by
  intro a b h
  unfold gordonAffineWinner at h
  simp only [hn, ↓reduceIte] at h
  obtain ⟨o, ho, h⟩ := h
  rw [← f29f_apB_iff a b (f29f_st n) (f29f_hs n)] at h
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hb a (f29f_hs n a)) b
    (f29f_hs n b)) o (f29f_hs n o)
  simp [h, ho] at this

theorem f29f_n6 : ∀ a b : ZMod 6, ¬ gordonAffineWinner 6 a b :=
  f29f_gen 6 (by decide) (by decide +kernel)

theorem f29f_n7 : ∀ a b : ZMod 7, ¬ gordonAffineWinner 7 a b :=
  f29f_gen 7 (by decide) (by decide +kernel)

theorem f29f_n8 : ∀ a b : ZMod 8, ¬ gordonAffineWinner 8 a b :=
  f29f_gen 8 (by decide) (by decide +kernel)

theorem f29f_n9 : ∀ a b : ZMod 9, ¬ gordonAffineWinner 9 a b :=
  f29f_gen 9 (by decide) (by decide +kernel)

theorem f29f_n10 : ∀ a b : ZMod 10, ¬ gordonAffineWinner 10 a b :=
  f29f_gen2 10 (by decide) (by decide +kernel)

theorem f29f_n11 : ∀ a b : ZMod 11, ¬ gordonAffineWinner 11 a b :=
  f29f_gen 11 (by decide) (by decide +kernel)

theorem f29f_n12 : ∀ a b : ZMod 12, ¬ gordonAffineWinner 12 a b :=
  f29f_gen2 12 (by decide) (by decide +kernel)

theorem f29f_n13 : ∀ a b : ZMod 13, ¬ gordonAffineWinner 13 a b :=
  f29f_gen 13 (by decide) (by decide +kernel)

theorem wishpool_solution : wishpool_target_prop := by
  intro n h1 h2
  interval_cases n
  · exact f29f_n6
  · exact f29f_n7
  · exact f29f_n8
  · exact f29f_n9
  · exact f29f_n10
  · exact f29f_n11
  · exact f29f_n12
  · exact f29f_n13
