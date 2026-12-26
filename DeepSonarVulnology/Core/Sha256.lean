/-
  原生纯 Lean 4 SHA-256 实现。
  初值与轮常量由前 64 个素数的平方根与立方根小数部分按定义计算，
  供宿主侧核验外部源文件字节摘要与切片完整性（不引入 C FFI 或外部依赖）。
-/
namespace DeepSonarVulnology.Core.Sha256

private partial def isPrime (n : Nat) : Bool := Id.run do
  if n < 2 then return false
  let mut d : Nat := 2
  while d * d <= n do
    if n % d == 0 then return false
    d := d + 1
  return true

private partial def collectPrimesLoop (count : Nat) : Array Nat := Id.run do
  let mut res : Array Nat := #[]
  let mut c : Nat := 2
  while res.size < count do
    if isPrime c then
      res := res.push c
    c := c + 1
  return res

/-- 整数平方根下取整 `⌊√n⌋`。 -/
private partial def intSqrt (n : Nat) : Nat := Id.run do
  if n < 2 then return n
  let mut lo : Nat := 1
  let mut hi : Nat := n
  while lo <= hi do
    let mid := (lo + hi) / 2
    let sq := mid * mid
    if sq == n then return mid
    else if sq < n then lo := mid + 1
    else hi := mid - 1
  return hi

/-- 整数立方根下取整 `⌊∛n⌋`。 -/
private partial def intCbrt (n : Nat) : Nat := Id.run do
  if n < 2 then return n
  let mut lo : Nat := 1
  let mut hi : Nat := n
  while lo <= hi do
    let mid := (lo + hi) / 2
    let cb := mid * mid * mid
    if cb == n then return mid
    else if cb < n then lo := mid + 1
    else hi := mid - 1
  return hi

private def pow2 (k : Nat) : Nat := (1 : Nat) <<< k

private def initialHash : Array UInt32 :=
  let primes := collectPrimesLoop 8
  let mask := pow2 32
  primes.map fun p =>
    UInt32.ofNat ((intSqrt (p * pow2 64)) % mask)

private def roundConstants : Array UInt32 :=
  let primes := collectPrimesLoop 64
  let mask := pow2 32
  primes.map fun p =>
    UInt32.ofNat ((intCbrt (p * pow2 96)) % mask)

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def padMessage (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (msg.size.toUInt64) * 8
  let mut out := msg.push 0x80
  while (out.size % 64) != 56 do
    out := out.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    out := out.push ((bitLen >>> shift).toUInt8)
  return out

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def wordToHex (w : UInt32) : String := Id.run do
  let mut chars : List Char := []
  for i in [0:8] do
    let shift : UInt32 := ((7 - i) * 4).toUInt32
    let nib := ((w >>> shift) &&& 0xf).toNat
    chars := chars ++ [hexDigit nib]
  return String.ofList chars

/-- 计算字节数组的 SHA-256 小写十六进制摘要（64 字符）。 -/
def digestHex (msg : ByteArray) : String := Id.run do
  let padded := padMessage msg
  let k := roundConstants
  let mut h := initialHash
  let blocks := padded.size / 64
  for blk in [0:blocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for i in [0:64] do
      let sum1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + sum1 + ch + k[i]! + w[i]!
      let sum0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := sum0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  let mut out := ""
  for word in h do
    out := out ++ wordToHex word
  return out

def digestString (s : String) : String :=
  digestHex s.toUTF8

end DeepSonarVulnology.Core.Sha256
