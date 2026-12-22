import Mathlib.CategoryTheory.EpiMono

/-!
# 同型射はモノ射かつエピ射である

同型射がモノ射であり、エピ射でもあること（例1.2.9 の後の地の文）を証明するためのファイル。
節に対応しない話題なので解説資料はない。
-/

open CategoryTheory

namespace Riehl

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C}

-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 例1.2.9 の後の地の文
-- ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
-- 同型射はモノ射であり、エピ射でもある。

#check @IsIso.mono_of_iso

-- 同型射はモノ射
theorem mono_of_iso' (f : X ⟶ Y) [IsIso f] : Mono f := ⟨by
  intro  c g h E
  erw [<- Category.comp_id g, <- IsIso.hom_inv_id f]
  rw [<- Category.assoc, E, Category.assoc, IsIso.hom_inv_id]
  simp
⟩

#check @IsIso.epi_of_iso

-- 同型射はエピ射
theorem epi_of_iso' (f : X ⟶ Y) [IsIso f] : Epi f := ⟨by
  intro c g h E
  rw [<- Category.id_comp g, <- IsIso.inv_hom_id f]
  rw [Category.assoc, E, IsIso.inv_hom_id_assoc]
⟩

end Riehl
