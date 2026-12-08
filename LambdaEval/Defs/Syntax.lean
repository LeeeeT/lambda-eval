namespace LambdaEval

/-- Untyped λ-calculus terms using de Bruijn indices. -/
inductive Term where
  | var (idx : Nat)
  | lam (body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

namespace Term

/-- AST node count `|t|`. -/
def size : Term → Nat
  | var _   => 1
  | lam b   => 1 + b.size
  | app f a => 1 + f.size + a.size

/-- Prefix-free unary encoding of a natural number: `n` ones followed by a `0`.
For closed terms every de Bruijn index is `< t.size`, so unary encoding stays polynomial
in `t.size` (quadratic at worst) while keeping encoding/decoding proofs simple. -/
def encodeNat : Nat → List Bool
  | 0     => [false]
  | n + 1 => true :: encodeNat n

/-- Prefix-free binary encoding of a λ-term:
- `var n`   ↦ `00` ++ `encodeNat n`
- `lam b`   ↦ `01` ++ `encode b`
- `app f a` ↦ `1`  ++ `encode f` ++ `encode a` -/
def encode : Term → List Bool
  | var n   => false :: false :: encodeNat n
  | lam b   => false :: true :: b.encode
  | app f a => true :: (f.encode ++ a.encode)

end Term
end LambdaEval
