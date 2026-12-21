module

public import Lean

open Lean

register_simp_attr tc_subst

public initialize tcLemmaExt : LabelExtension ←
  registerLabelAttr `tc_lemma "typing and computation lemmas used by the tc tactic"
