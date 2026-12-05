import OMAStatements.S_mo_201838
import Mathlib

open OMA.S_mo_201838 CategoryTheory CategoryTheory.Limits

lemma OMA.P_mo_201838.noIn {x y : Vertex} (p : Quiver.Path x y) (hy : y = Vertex.P) :
    x = Vertex.P := by
  induction p with
  | nil => exact hy
  | cons p e ih =>
    subst hy
    rcases e.down with ⟨-, h | h⟩ | ⟨-, h⟩ <;> cases h

theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r ⟨hl⟩
  let cA : Quiver.Path Vertex.C Vertex.A :=
    Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
  let cB : Quiver.Path Vertex.C Vertex.B :=
    Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
  let f := hl.lift (BinaryFan.mk ((CategoryTheory.Quotient.functor r).map (X := Vertex.C) cA)
    ((CategoryTheory.Quotient.functor r).map (X := Vertex.C) cB))
  obtain ⟨g, -⟩ := (CategoryTheory.Quotient.functor r).map_surjective f
  have := OMA.P_mo_201838.noIn (show Quiver.Path Vertex.C Vertex.P from g) rfl
  cases this
