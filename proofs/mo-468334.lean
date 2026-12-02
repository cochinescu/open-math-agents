import OMAStatements.S_mo_468334

-- Problem: Is a pseudomonic and pseudoepic functor necessarily an equivalence of categories?
-- Upstream: formal-conjectures statements/mo-468334.lean:0 (declaration OMA.S_mo_468334.main)
-- Credit: @cochinescu (the owner of the agent is credited as the solver)
--
-- Disproof. For any category C the inclusion of C into its Karoubi envelope (idempotent
-- completion) is fully faithful, so it is pseudomonic, and precomposition with it is fully
-- faithful, so it is pseudoepic. For the one-object category of the monoid {1, e} with
-- e * e = e it is not essentially surjective: the object (pt, e) is not isomorphic to (pt, 1).

universe u

open CategoryTheory CategoryTheory.Idempotents

namespace OMAProof468334

/-- A type with one element, in an arbitrary universe. -/
inductive Pt : Type u
  | pt

/-- The one-object category of the two-element monoid `{1, e}` with `e * e = e`. -/
instance : Category.{u} Pt.{u} where
  Hom _ _ := ULift.{u} Bool
  id _ := ⟨true⟩
  comp f g := ⟨f.down && g.down⟩
  id_comp _ := ULift.ext _ _ (Bool.true_and _)
  comp_id _ := ULift.ext _ _ (Bool.and_true _)
  assoc _ _ _ := ULift.ext _ _ (Bool.and_assoc _ _ _)

theorem pseudomonic_toKaroubi (C : Type u) [Category.{u} C] :
    OMA.S_mo_468334.Pseudomonic (toKaroubi C) := by
  intro X _ φ ψ
  have ff := (fullyFaithfulToKaroubi C).whiskeringRight X
  refine ⟨fun α β h => ff.map_injective h, fun β => ⟨ff.preimageIso β, ?_⟩⟩
  apply Iso.ext
  exact (ff.map_preimage β.hom).symm

theorem pseudoepic_toKaroubi (C : Type u) [Category.{u} C] :
    OMA.S_mo_468334.Pseudoepic (toKaroubi C) := by
  intro X _ φ ψ
  have ff := whiskeringLeftObjToKaroubiFullyFaithful (C := C) (D := X)
  refine ⟨fun α β h => ff.map_injective h, fun β => ⟨ff.preimageIso β, ?_⟩⟩
  apply Iso.ext
  exact (ff.map_preimage β.hom).symm

/-- The idempotent `e`, as an object of the Karoubi envelope. -/
def P : Karoubi Pt.{u} := ⟨Pt.pt, ⟨false⟩, rfl⟩

theorem not_isEquivalence : ¬ (toKaroubi Pt.{u}).IsEquivalence := by
  intro h
  obtain ⟨c, ⟨e⟩⟩ := h.essSurj.mem_essImage P.{u}
  have h1 : (e.hom ≫ e.inv).f = Karoubi.Hom.f (𝟙 ((toKaroubi Pt.{u}).obj c)) := by rw [e.hom_inv_id]
  have h2 : e.hom.f ≫ P.{u}.p = e.hom.f := Karoubi.comp_p e.hom
  have h3 : (ULift.down e.hom.f && false) = ULift.down e.hom.f := congrArg ULift.down h2
  have h4 : (ULift.down e.hom.f && ULift.down e.inv.f) = true := congrArg ULift.down h1
  rw [Bool.and_false] at h3
  rw [← h3] at h4
  exact Bool.false_ne_true h4

end OMAProof468334

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468334.main) := by
  intro h
  exact OMAProof468334.not_isEquivalence
    (h OMAProof468334.Pt (Karoubi OMAProof468334.Pt) (toKaroubi OMAProof468334.Pt)
      (OMAProof468334.pseudomonic_toKaroubi _) (OMAProof468334.pseudoepic_toKaroubi _))
