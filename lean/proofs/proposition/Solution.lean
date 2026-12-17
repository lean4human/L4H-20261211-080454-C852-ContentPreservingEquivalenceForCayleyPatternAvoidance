import Target
def ccOK {m a n k : ℕ} (p : Fin m → Fin a) (w : Fin n → Fin k) : Prop :=
  (∀ y, ∃ x, w x = y) ∧
  ¬ ∃ t : Fin m → Fin n, (∀ i j, i < j → t i < t j) ∧
    ∀ i j, i < j → ((w (t i) < w (t j) ↔ p i < p j) ∧
      (w (t i) = w (t j) ↔ p i = p j))

instance {m a n k : ℕ} (p : Fin m → Fin a) (w : Fin n → Fin k) :
    Decidable (ccOK p w) := by unfold ccOK; infer_instance

abbrev ccA {m a : ℕ} (p : Fin m → Fin a) (n k : ℕ) :=
  {w : Fin n → Fin k // ccOK p w}

def ccRev {n k : ℕ} (w : Fin n → Fin k) := fun i => (w i).rev

lemma ccFlip {m a n k : ℕ} {p : Fin m → Fin a} {w : Fin n → Fin k}
    (h : ccOK p w) : ccOK (ccRev p) (ccRev w) := by
  constructor
  · intro y
    obtain ⟨i,hi⟩ := h.1 y.rev
    exact ⟨i,by simp [ccRev,hi]⟩
  · rintro ⟨t,ht,he⟩
    apply h.2
    refine ⟨t,ht,?_⟩
    intro i j hij
    have hh := he i j hij
    simp [ccRev] at hh
    exact ⟨by omega,by omega⟩

def ccEquiv {m a : ℕ} (p : Fin m → Fin a) (n k : ℕ) :
    ccA p n k ≃ ccA (ccRev p) n k where
  toFun w := ⟨ccRev w.val,ccFlip w.property⟩
  invFun w := ⟨ccRev w.val,by
    have he : ccRev (ccRev p) = p := by funext i; simp [ccRev]
    have h := ccFlip w.property
    rw [he] at h
    exact h⟩
  left_inv w := Subtype.ext (by funext i; simp [ccRev])
  right_inv w := Subtype.ext (by funext i; simp [ccRev])

def ccP : Fin 3 → Fin 2 := ![0,0,1]

def ccZeros (w : Fin 3 → Fin 2) := Fintype.card {i // w i = 0}

abbrev ccGroup (p : Fin 3 → Fin 2) := {w : ccA p 3 2 // ccZeros w.val = 2}

lemma ccTwo : Fintype.card (ccGroup ccP) = 2 := by decide +kernel
lemma ccThree : Fintype.card (ccGroup (ccRev ccP)) = 3 := by decide +kernel


theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hp : Function.Surjective ccP := by
    intro y
    fin_cases y
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  have hq : Function.Surjective (ccRev ccP) := by
    intro y
    obtain ⟨i,hi⟩ := hp y.rev
    exact ⟨i,by simp [ccRev,hi]⟩
  have he : ∃ e : ccA ccP 3 2 ≃ ccA (ccRev ccP) 3 2,
      ∀ w, ccZeros w.val = ccZeros (e w).val := by
    obtain ⟨e,he⟩ := h 3 2 2 ccP (ccRev ccP) hp hq
      (fun n k => Nat.card_congr (ccEquiv ccP n k)) 3 2
    refine ⟨e, fun w => ?_⟩
    have he' := he w 0
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he'
    exact he'
  obtain ⟨e,he⟩ := he
  let g : ccGroup ccP ≃ ccGroup (ccRev ccP) :=
    { toFun := fun w => ⟨e w.val, (he w.val).symm.trans w.property⟩
      invFun := fun w => ⟨e.symm w.val, by rw [he,e.apply_symm_apply]; exact w.property⟩
      left_inv := fun w => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply _) }
  have bad := Fintype.card_congr g
  rw [ccTwo,ccThree] at bad
  contradiction
