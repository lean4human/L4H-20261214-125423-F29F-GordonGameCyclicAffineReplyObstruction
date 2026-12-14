import Target

instance gordonLegalDecidable {G : Type*} [DecidableEq G] (advance : G → G → G)
    (x : G) (v u : Finset G) (d : G) : Decidable (gordonLegal advance x v u d) := by
  unfold gordonLegal
  infer_instance

instance gordonAffinePolicyDecidable {n : ℕ} [NeZero n] (a b : ZMod n) :
    ∀ winner fuel vertex visited used last,
      Decidable (gordonAffinePolicy a b winner fuel vertex visited used last)
  | winner, 0, v, seen, used, last => by
    simp only [gordonAffinePolicy]
    infer_instance
  | true, fuel + 1, v, seen, used, last => by
    let d := a * last + b
    haveI := gordonAffinePolicyDecidable a b false fuel (v + d)
      (insert (v + d) seen) (insert d used) d
    simp only [gordonAffinePolicy]
    change Decidable (gordonLegal (· + ·) v seen used d ∧ _)
    infer_instance
  | false, fuel + 1, v, seen, used, last => by
    haveI (d : ZMod n) := gordonAffinePolicyDecidable a b true fuel (v + d)
      (insert (v + d) seen) (insert d used) d
    simp only [gordonAffinePolicy]
    infer_instance

instance gordonAffineWinnerDecidable (n : ℕ) [NeZero n] (a b : ZMod n) :
    Decidable (gordonAffineWinner n a b) := by
  unfold gordonAffineWinner
  split <;> infer_instance

theorem noAffineAt6 : ∀ a b : ZMod 6, ¬ gordonAffineWinner 6 a b := by
  decide +kernel

theorem noAffineAt7 : ∀ a b : ZMod 7, ¬ gordonAffineWinner 7 a b := by
  decide +kernel

theorem noAffineAt8 : ∀ a b : ZMod 8, ¬ gordonAffineWinner 8 a b := by
  decide +kernel

theorem noAffineAt9 : ∀ a b : ZMod 9, ¬ gordonAffineWinner 9 a b := by
  decide +kernel

theorem noAffineAt10 : ∀ a b : ZMod 10, ¬ gordonAffineWinner 10 a b := by
  decide +kernel

theorem noAffineAt11 : ∀ a b : ZMod 11, ¬ gordonAffineWinner 11 a b := by
  decide +kernel

theorem noAffineAt12 : ∀ a b : ZMod 12, ¬ gordonAffineWinner 12 a b := by
  decide +kernel

theorem noAffineAt13 : ∀ a b : ZMod 13, ¬ gordonAffineWinner 13 a b := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop gordonNoAffineWinner
  intro n hmin hmax
  interval_cases n
  · exact noAffineAt6
  · exact noAffineAt7
  · exact noAffineAt8
  · exact noAffineAt9
  · exact noAffineAt10
  · exact noAffineAt11
  · exact noAffineAt12
  · exact noAffineAt13
