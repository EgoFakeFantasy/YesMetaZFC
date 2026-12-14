import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowGraft
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowRecode

/-! # 同基容纳的基步与实际主码步

只要求每次最大化后的参数满足回拉刚性；同高时可直接用已固定的 A，
不必另设一列标准参数。-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R l P G C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



theoremₛ dj_window_solid_base_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (ah : M.mem A H) : Dj_window_solid_d k ω A H A := by
  have th := ja_value_trans_l K lh
  obtain_dep ⟨l,C,hi⟩ := spred_exists_l I Z ⟨A,ah⟩ (th A ah)
  refine ⟨l,C,A,hi,dj_window_receipt_l Z
    (fun X B U => B = A → Dj_window_resident_d A H A X U) hw ob lh hi ah ?_⟩
  intro γ X B c U R j og lx sx f _ ba eq
  subst B
  have base := (f.s0_l I).window_base_l Z sx hi (ja_value_trans_l K lx) ba
  have same := f.inject.2 U A A base ba
  subst U
  have sub := dj_window_compare_l Z og lx ob lh sx hi f ba
  rcases dj_window_segment_l Z og lx ob lh sub with same | xh
  · exact .inl ⟨same,rfl⟩
  exact .inr ⟨β,H,ob,lh,xh,ah,fun _ _ _ hz _ => hz⟩

theoremₛ Dj_window_solid_d.descend_l
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lh : Ja_value_d A β H)
    (hi : Spred_d I l H P C) (amen : Ra_closed_d P H)
    (ca : Dj_core_d k ω A) (cp : Dj_core_d k ω P)
    (pr : Ra_pr1_d k ω l H θ) (wt : M.mem ω θ) (ph : M.mem p H)
    (gen : Ra_r1_gen_d k ω l H θ p) (h : Ra_r1_d k ω A β l H θ p α Y V d S)
    (ay : M.mem A Y) (vm : Ra_closed_d V Y)
    (relative : ∀ t, M.mem t Y → ∀ z, M.mem z H → M.MemberSubset z t → M.mem z Y)
    (old : Dj_window_solid_d k ω A H P)
    (fixed : ∀ {g b}, Spred_s1map_d I l C l C g hi.1 hi.1 → Rd_entry_d A A g →
      Rd_entry_d b p g → Ra_r1_gen_d k ω l H θ b → b = p) :
    Dj_window_solid_d k ω A Y V := by
  have low : M.MemberSubset θ H := fun x xt => h.initial _ ((h.height x).mp xt).1
  have lim := ja_pr1_limit_l Z hw ob lh low pr
  obtain_dep ⟨φ,hp,hc,names⟩ := h.window_names_l Z hw ob lh hi amen lim gen
  obtain_dep ⟨D,G,machine,good⟩ :=
    h.presentation_l Z hw ob lh pr hi ph wt amen ca cp hp hc names
  have native := h.native_graph_l Z hw ob lh pr hi ph wt ay hp hc machine good
  exact machine.window_graft_l Z hw ob lh amen ph h vm lim relative native hp hc good old fixed


end YesMetaZFC.SetTheory.InnerModel
