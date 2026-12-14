import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowGeneration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenMaster
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaProgram

/-! # 低壳中实际 Σ₁ 定义的相对可构造性

将一个外式连同全部静参编作一条真实内码，用既有的四个证书
读每一项。不在 L[B] 中重设真值谓词或解释模型的自然数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z

theoremₛ dj_window_query_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d B α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X)
    {n} {φ : Formula 1 (n+2)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (ξ : Env (smdl_structure_l I (R := R) sx.1.2.1) n)
    (p : {v // M.mem v X}) (sub : M.MemberSubset Q X)
    (test : ∀ x : {v // M.mem v X}, Formula.satisfies ((ξ.push p).push x) φ ↔ M.mem x.val Q) :
    ∃ u a i s, M.mem u X ∧ M.mem a X ∧ M.mem i X ∧ M.mem s X ∧
      ∀ z, M.mem z Q ↔ M.mem z X ∧ Dj_cut_probe_d k X U z u a i s := by
  obtain_dep ⟨a,l,F,r,i,b,s,form,iw,bw,fs,read⟩ :=
    dj_sigma_program_l Z hw sx (ja_value_trans_l K lx) hp cp ξ
  have query : Ra_s1_subset_d I ω c X X Q := by
    refine ⟨a,l,F,r,b,s,p.val,i,form,bw,fs,p.property,iw,?_⟩
    intro x
    constructor
    · intro xq
      have xx := sub x xq
      exact ⟨xx,(read p ⟨x,xx⟩).mpr ((test ⟨x,xx⟩).mpr xq)⟩
    rintro ⟨xx,wit⟩
    exact (test ⟨x,xx⟩).mp ((read p ⟨x,xx⟩).mp wit)
  exact dj_window_probe_l Z hw oa lx sx amen (fun _ h => h) query

/-! # 一级真主码仍在同一相对构造宇宙

分别处理下层为真初段、下层与上层同高。后一支没有把全体序数
的高度误当作上层参数。
-/

theoremₛ Ra_r1_d.window_read_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d B α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X)
    (px : M.mem p X) (h : Ra_r1_d k ω B α c X θ p β Y Q d S) :
    ∃ u a i s, M.mem u X ∧ M.mem a X ∧ M.mem i X ∧ M.mem s X ∧
      ∀ z, M.mem z Q ↔ M.mem z X ∧ Dj_cut_probe_d k X U z u a i s := by
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let x : N.Domain := ⟨p,px⟩
  have sub : M.MemberSubset Q X := fun z zq => h.initial z (h.model.2.1 z zq)
  rcases KP.ordinal_trichotomy_l k h.index.1 oa with eq | ba | ab
  · have same : Y = X := ja_value_unique_l K (eq ▸ h.level) lx
    have ht : Ra_height_d θ X := same ▸ h.height
    obtain_dep ⟨φ,hp,cp,test⟩ := h.code.amen_height_l Z hw oa lx sx amen ht px
    let ξ : Env N 0 := ⟨fun i => i.elim0,fun _ => x⟩
    refine dj_window_query_l Z hw oa lx sx amen hp cp ξ x sub ?_
    intro z
    refine (Formula.closed_env_l φ cp ?_).trans (test z)
    exact funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  · obtain_dep ⟨r,rx,ord⟩ := ja_ordinal_part_l Z oa lx (ja_value_mem_l K ba h.level lx)
    have same := Z.1.eq_of_same_members r θ (fun v => (ord v).trans (h.height v).symm)
    have tx : M.mem θ X := same ▸ rx
    obtain_dep ⟨φ,hp,cp,test⟩ := h.code.amen_definable_l Z hw oa lx sx amen tx px
    let ξ : Env N 1 := ⟨fun _ => x,fun _ => x⟩
    refine dj_window_query_l Z hw oa lx sx amen hp cp ξ ⟨θ,tx⟩ sub ?_
    intro z
    refine (Formula.closed_env_l φ cp ?_).trans (test z)
    exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  exact (KP.mem_irrefl_d k α (h.index.2.1 α ab)).elim

theoremₛ Ra_r1_d.window_master_l
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d B α X)
    (sx : Spred_d I c X U R) (amen : Ra_closed_d U X) (hu : Ja_member_d B U)
    (px : M.mem p X) (h : Ra_r1_d k ω B α c X θ p β Y Q d S) :
    Ja_member_d B Q := by
  obtain_dep ⟨u,a,i,s,ux,ax,ix,ss,probe⟩ := h.window_read_l Z hw oa lx sx amen px
  obtain_dep ⟨m,om,am⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨H,lh⟩ := ja_value_exists_l K B m
  have hx : Ja_member_d B X := ⟨m,H,om,lh,ja_value_mem_l K am.predecessor_mem lx lh⟩
  exact hx.window_probe_l Z hu hx ux ax ix ss probe

end YesMetaZFC.SetTheory.InnerModel
