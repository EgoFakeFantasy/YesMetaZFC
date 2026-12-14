import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindowJoin

/-! # 同一低标记保证高像在十三个 rud 运算下封闭。

这里只枚举固定外部函数签名；由此取得的闭性供原有的模型内部长度的有限串引理使用。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω X U c R P G l C Y V d S T W j f g D E θ ν p κ δ η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z



variable (oa : M.IsOrdinal α) (ly : Ja_value_d A α Y)
  {lo : Spred_d I d Y V S} {hi : Spred_d I l H P C}
  (r : Dj_names_d k ω lo hi D G)

local_alias "N" => smdl_structure_l I (R := S) lo.1.2.1
local_alias "J" => smdl_structure_l I (R := C) hi.1.2.1
local_alias "Low" => {z // M.mem z Y}
local_alias "High" => {z // M.mem z H}

include oa ly r


private theoremₛ dj_window_rud_list_l (th : M.TransitiveSet H)
    (cl : Rd_closed_d H) (ops : List Rd_sym) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j W},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) →
      (∀ z, M.mem z W ↔ ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a z G) →
      ∀ e ∈ ops, ∀ a b c, M.mem a W → M.mem b W → M.mem c W →
        ∀ z, Rd_fun_d e a b c z → M.mem z W := by
  induction ops with
  | nil =>
    obtain_dep ⟨p,py⟩ := lo.1.2.1
    exact ⟨p,py,fun _ _ _ _ _ _ ne => (List.not_mem_nil ne).elim⟩
  | cons e ops ih =>
    obtain_dep ⟨p,py,ih⟩ := ih
    let φ : Formula 1 4 := rd_graph_m e (.bound 1) (.bound 2) (.bound 3) .newest
    have hp : φ.IsDelta0 := rd_graph_delta_l ..
    have cp : φ.FreeClosed := rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl
    have test : Dj_query_d J (n := 4)
        (fun x => Rd_fun_d e (x 1).val (x 2).val (x 3).val (x 0).val) := by
      refine ⟨4,pr_base_m φ,Sum.inl,.bounded (.pure hp),pr_base_closed_l φ cp,fun x => ?_⟩
      rw [pr_base_sat_l I k hi th _ _ hp]
      exact rd_graph_sat_l k ..
    obtain_dep ⟨q,qy,mark⟩ := r.window_access_l Z oa ly test
    obtain_dep ⟨u,tag⟩ := I.total p q
    have uy := (ja_value_closed_l K oa ly).1 .opair _ _ _ py qy qy u (rd_opair_value_l Z.1 tag)
    refine ⟨u,uy,?_⟩
    intro c' X' U' R' j' W' sx f tx ur image l hl
    obtain ⟨pr,qr⟩ := f.window_split_l Z sx lo tx (ja_value_trans_l K ly) ur tag
    rcases List.mem_cons.mp hl with eq | old
    · subst l
      have sub : M.MemberSubset W' H := by
        intro z zw
        obtain_dep ⟨_,_,az⟩ := (image _).mp zw
        exact (r.fn.bound_l az).2
      intro a b c aw bw cw z graph
      let v : Fin 3 → High := Fin.cases ⟨a,sub _ aw⟩
        (Fin.cases ⟨b,sub _ bw⟩ (fun _ => ⟨c,sub _ cw⟩))
      have hit : ∀ i, M.mem (v i).val W' :=
        Fin.cases aw (Fin.cases bw (fun _ => cw))
      have zh := cl e a b c (sub _ aw) (sub _ bw) (sub _ cw) z graph
      obtain ⟨w,ww,gw⟩ := mark sx f tx qr image v hit ⟨⟨z,zh⟩,graph⟩
      exact rd_fun_unique_l Z.1 gw graph ▸ ww
    · exact ih sx f tx pr image l old

theoremₛ Dj_names_d.window_rud_l (th : M.TransitiveSet H) (cl : Rd_closed_d H) :
    ∃ p, M.mem p Y ∧ ∀ {c X U R j W},
      ∀ sx : Spred_d I c X U R, Spred_s1map_d I c R d S j sx.1 lo.1 →
      M.TransitiveSet X → (∃ x, Rd_entry_d x p j) →
      (∀ z, M.mem z W ↔ ∃ a, (∃ b, Rd_entry_d b a j) ∧ Rd_entry_d a z G) →
      Rd_closed_d W := by
  obtain_dep ⟨p,py,mark⟩ := dj_window_rud_list_l Z oa ly r th cl
    [.pair,.diff,.prod,.mid,.last,.union,.range,.mem,.fibers,.opair,.triple,.adj,.fiber]
  refine ⟨p,py,?_⟩
  intro c' X' U' R' j' W' sx f tx pr image l
  exact mark sx f tx pr image l (by cases l <;> decide)

end YesMetaZFC.SetTheory.InnerModel
