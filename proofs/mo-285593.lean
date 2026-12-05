import OMAStatements.S_mo_285593

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_285593.main := by
  intro C _ S I W e hW diag hdiag swap hswap X f H hH
  refine ⟨⟨fun n => I.obj (X n), fun n => swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n)⟩,
    fun b => ⟨⟨fun n => (e b).app (X n), fun n => ?_⟩, fun n => hW b (X n)⟩⟩
  have nat := (e b).naturality (H n)
  simp only [Functor.id_map] at nat
  calc S.map ((e b).app (X n)) ≫ swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n)
      = ((e b).app (S.obj (X n)) ≫ diag (S.obj (X n))) ≫ I.map (H n) := by
        rw [← Category.assoc, hswap, Category.assoc]
    _ = (e b).app (S.obj (X n)) ≫ (e b).app (I.obj (S.obj (X n))) ≫ I.map (H n) := by
        rw [hdiag, Category.assoc]
    _ = ((e b).app (S.obj (X n)) ≫ H n) ≫ (e b).app (X (n + 1)) := by
        rw [← nat, Category.assoc]
    _ = f b n ≫ (e b).app (X (n + 1)) := by rw [hH]
