import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorCompose

/-! # 将源层的颜色条件送过一次实际读名

给定中间归约及其下一层读名，高层库存既可能直接只经中间层，
也可能已经经过任意更低的读名。两种情形统一为高层的内部条件，
无须对外部自然数作归纳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A α X c P S B d Q R C e V W D F E G U H J L N :
  M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {low : Spred_d I c X P S} {mid : Spred_d I d B Q R}
  {high : Spred_d I e C V W}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
  (am : Ra_closed_d P X) (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P)
  (kx : M.mem κ X) (cb : Dj_core_d k ω B) (f : Dj_names_d k ω low mid D F)
  (g : Dj_names_d k ω mid high E G) (pool : Dj_sigma_pool_d k ω κ c X J)
  (r : Dj_named_pool_d k ω κ D F B J L) (t : Dj_named_pool_d k ω κ E G C L N)

variable {η β γ L₀ : M.Domain}
  (ke : M.mem κ η) (le : M.IsLimitOrdinal η) (ll : Ja_value_d A η L₀)
  (ob : M.IsOrdinal β) (lb : Ja_value_d A β B)
  (oc : M.IsOrdinal γ) (lc : Ja_value_d A γ C)
  (vc : Ra_closed_d V C) (cc : Dj_core_d k ω C)
  (kb : M.mem κ B) (kc : M.mem κ C)
  (idx : Dj_name_index_d k mid κ E G)

include hw ke le ll cb g t ob lb oc lc vc cc kb kc idx

theoremₛ Dj_color_input_d.through_l
    (input : Dj_color_input_d k ω κ A L₀ d B Q L) :
    Dj_color_input_d k ω κ A L₀ e C V N := by
  have tb := ja_value_trans_l K lb
  have tc := ja_value_trans_l K lc
  apply Or.inr
  rcases input with ⟨src,p⟩ | ⟨c,X,P,D,F,J,src,mach,p,r⟩
  · exact ⟨d,B,Q,E,G,L,src,g.machine_l Z hw tb oc lc vc idx,p,t⟩
  have aux := src
  obtain_dep ⟨⟨α,oa,lx⟩,⟨S,low⟩,cut,cx,cp,_,inc,_⟩ := aux
  have am : Ra_closed_d P X := ⟨(ja_value_closed_l K oa lx).1,cut⟩
  have kx := inc _ (ja_value_ordinals_l K le.1 ll κ ke)
  obtain ⟨f,ri⟩ := mach.decode_l Z hw oa lx low am mid tb (ja_value_closed_l K ob lb).1
  obtain_dep ⟨U,H,comb,dom,val⟩ := f.compose_l Z hw cc g
  have ci := Dj_name_index_d.composite_l Z (tb _ kb) (tc _ kc) f comb ri idx dom val
  exact ⟨c,X,P,U,H,J,src,comb.machine_l Z hw (ja_value_trans_l K lx) oc lc vc ci,p,
    r.flatten_l Z hw oa lx am cx cp kx cb f g p t dom val⟩

end YesMetaZFC.SetTheory.InnerModel
