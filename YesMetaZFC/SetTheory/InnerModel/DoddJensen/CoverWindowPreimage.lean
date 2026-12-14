import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowPreserve
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHullImage

/-! # 双语图下的闭集原像

沿用 Jensen/PredicateSkolemHullImage 的内部有限列搬运。
不使用真值的反射方向：两语的有界初等性和源顺从已足够。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theoremₛ dj_window_codes_l (Z : M.Models ZF)
    {ω c X A R d Y B S j α β} (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (hx : Ja_value_d A α X) (hy : Ja_value_d B β Y)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1) :
    let I := kp_pair_l (ZF.modelsKP Z)
    (∀ n, M.mem n ω → Rd_entry_d n n j) ∧ ∀ a n F r, Ss1_formula_d I ω a n F r → Rd_entry_d a a j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨u,uX⟩ := sx.1.2.1
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l K
  have nt n (hn : M.mem n ω) := ja_natural_mem_l Z hx uX ((nat n).mp (hw.eq_l Z.1 hw' ▸ hn))
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  have hf := f.hf_fixed_l Z hw rank sx sy tx ty (ja_value_closed_l K oa hx).1 nt
  exact ⟨by balance [f.nat_fixed_l Z hw] ,fun a n F r ha => hf a (rd_sformula_mem_l Z hw
    (rd_v_limit_closed_l Z (hw.isLimitOrdinal k) rank) (fun i hi => ZF.v_ordinal_mem_l I Z rank hi) ha.1)⟩

theoremₛ Ra_sw_closed_d.window_preimage_l (Z : M.Models ZF)
    {ω α β γ δ A X L c R B Y P d S j H H' l N e W U V}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (src : Spred_d (kp_pair_l (ZF.modelsKP Z)) l X U N)
    (dst : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y V W)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) l N e W j src.1 dst.1)
    (amen : Ra_closed_d U X)
    (h : Ra_sw_closed_d (ZF.modelsKP Z) ω V Y P H')
    (pre : ∀ x, M.mem x H ↔ ∃ y, M.mem y H' ∧ Rd_entry_d x y j) :
    Ra_sw_closed_d (ZF.modelsKP Z) ω U X L H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  have cl := (ja_value_closed_l K oa hx).1
  obtain ⟨nat,code⟩ := dj_window_codes_l Z hw oa hx hy sx sy g
  have inc x (hx : M.mem x H) := ((pre x).mp hx).elim fun _ hx => f.inject.1.input_mem_of_pairMember hx.2
  refine ⟨inc,?_⟩
  intro u hu a n F l ha i hi b hb s fs x xX val
  obtain_dep ⟨v,vH,uv⟩ := (pre u).mp hu
  have fsX := fs.mono_target_l I inc
  obtain_dep ⟨t,_,st⟩ := f.inject.1.2.2 s (rd_finite_seq_mem_l Z hw cl (inc u hu) hb fsX)
  have ft := g.function_image_l k sx sy tx ty cl (nat b hb) st fsX
  have ft' := fn0_function_l k ((fn0_of_function_l k ft).retarget_l (C := H') fun l y ly => by
    have lb := ft.input_mem_of_pairMember ly
    obtain_dep ⟨z,zH,lz⟩ := fs.2.2 l lb
    obtain_dep ⟨y',yH,zy⟩ := (pre z).mp zH
    have ly' := (g.entry_l k sx sy tx ty (nat l ((hw.isOrdinal k).transitive b hb l lb)) zy st).mp lz
    exact ft.1.2 l y' y ly' ly ▸ yH)
  obtain_dep ⟨y,yY,xy⟩ := f.inject.1.2.2 x xX
  have out := g.window_choice_l Z oa hx ob hy og hl od hp sx sy src dst f amen
    uv (code a n F l ha) (nat i hi) st xy val
  exact (pre x).mpr ⟨y,h.2 v vH a n F l ha i hi b hb t ft' y yY out,xy⟩

end YesMetaZFC.SetTheory.InnerModel
