module

public import Comparisons.PluralDefinitesFindings

/-!
# Judgments about plural definites: tiers (generated)

Auto-generated from `standing/plural-definites.toml` by `scripts/standing.py tiers`. Do not edit by
hand: edit the TOML, which has the evidence for each label, and re-run the generator.
-/

@[expose] public section

namespace PluralDefinites

/-- The tier of each judgment. -/
def Finding.tier : Finding → Tier
  | .positiveAll => .standard
  | .positiveNone => .standard
  | .positiveMixedNotTrue => .supported
  | .positiveMixedNeither => .supported
  | .negatedAll => .standard
  | .negatedNone => .standard
  | .negatedMixedNotTrue => .contested
  | .negatedMixedNeither => .contested
  | .positivePresupposes => .claimed
  | .negatedPresupposes => .claimed

end PluralDefinites
