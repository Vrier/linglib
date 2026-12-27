module

public import VersoBlueprint

/-! # TeX macros shared by the pages -/

public section

tex_prelude r#"
\newcommand{\sem}[1]{[\![#1]\!]}
\newcommand{\opE}{[\exists]}
\newcommand{\opA}{[\forall]}
\newcommand{\opN}{[\mathrm{Neg}]}
\newcommand{\acc}{\mathrel{R}}
\newcommand{\claim}{c}
\newcommand{\lex}[1]{\textit{#1}}
"#
