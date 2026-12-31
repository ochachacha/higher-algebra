module

public import HASpec.Ch04.S08.S01.I017
import HABook.Ch04.S08.S01.I016

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory (IsPresentableQuasicategory IsQuasicategoryLeftAdjoint SmallQuasicategory
  fullSubcategory quasicategory_ihom)
open HigherToposTheory.PointwiseKanExtension (quasicategory_fullSubcategory)

universe u

namespace HABook

private theorem isPresentable_tensorRightAdjoints
    (C D : SmallQuasicategory.{u + 1})
    (hC : IsPresentableQuasicategory.{u, u + 1} C.1)
    (hD : IsPresentableQuasicategory.{u, u + 1} D.1) :
    letI : C.1.Quasicategory := C.2
    letI : D.1.Quasicategory := D.2
    letI : ((ihom C.1.op).obj D.1).Quasicategory := quasicategory_ihom _ _
    let RFun (X Y : SSet.{u + 1}) : ((ihom X.op).obj Y).Subcomplex :=
      fullSubcategory ((ihom X.op).obj Y) fun x ↦
        ∃ L : Y ⟶ X.op, IsQuasicategoryLeftAdjoint L
          ((functionSpaceVertexEquiv X.op Y).symm (HomotopyCategory.objEquiv x))
    let R : SSet.{u + 1} := RFun C.1 D.1
    let Rsq : SmallQuasicategory.{u + 1} := ⟨R, quasicategory_fullSubcategory _⟩
    IsPresentableQuasicategory.{u, u + 1} Rsq.1 := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  exact presentableRightAdjointsFromOpposite.{u} C.1 D.1 hC hD

end HABook
