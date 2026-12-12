import Mathlib.CategoryTheory.EpiMono

/-!
# 分裂エピ射・分裂モノ射と同型

モノ射かつ分裂エピ射である射は同型であること（演習1.2.vi (ii)）と、その双対を証明するための
ファイル。4.5 の補題4.5.11 (iii) で使う。節に対応しない話題なので解説資料はない。
-/

open CategoryTheory

namespace Riehl

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C}

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 演習1.2.vi (ii) とその双対
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
/-
モノ射かつ分裂エピ射である射は同型である。双対的に、エピ射かつ分裂モノ射である射は同型である。

射 f : X → Y が分裂エピ射であるとは、s : Y → X で s ≫ f = 1_Y を満たすものがあることで、分裂モノ射
であるとは、r : Y → X で f ≫ r = 1_X を満たすものがあること。`IsSplitEpi f` と `IsSplitMono f` は
それぞれ、そのような s、r が存在するという命題である。
-/

#check @IsSplitEpi
#check @SplitEpi
#check @IsSplitMono
#check @SplitMono

#check @isIso_of_mono_of_isSplitEpi

-- モノ射かつ分裂エピ射なら同型
theorem isIso_of_mono_of_isSplitEpi' (f : X ⟶ Y) [Mono f] [IsSplitEpi f] : IsIso f := sorry

#check @isIso_of_epi_of_isSplitMono

-- エピ射かつ分裂モノ射なら同型
theorem isIso_of_epi_of_isSplitMono' (f : X ⟶ Y) [IsSplitMono f] [Epi f] : IsIso f := sorry

end Riehl
