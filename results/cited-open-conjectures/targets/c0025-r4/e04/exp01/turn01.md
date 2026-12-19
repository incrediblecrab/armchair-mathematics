```python
from fractions import Fraction
from itertools import product, combinations
from math import comb
from shutil import which
import subprocess

N = 17971200
if which("gap"):
    program = r'''
SizeScreen([240, 1000]);;
name := "2F4(2)'";;
t := fail;;
if LoadPackage("tomlib") <> fail then t := TableOfMarks(name); fi;
if t <> fail then
  s := SubsTom(t);; m := MarksTom(t);; n := Length(s);;
  ord := List(m, r -> 17971200 / r[1]);;
  norm := List([1..n], i -> ord[i]*Last(m[i]));;
  gens := [];; maximal := List([1..n], i -> i < n);;
  for i in [1..n] do
    x := ord[i];
    for j in [1..Length(s[i])-1] do
      k := s[i][j];
      x := x - gens[k] * (m[i][j]*ord[i]/norm[k]);
      if i < n then maximal[k] := false; fi;
    od;
    gens[i] := x;
    if x <> 0 and x <> Phi(ord[i]) then Error("bad generator count"); fi;
  od;
  cyc := Filtered([1..n], i -> gens[i] > 0);;
  mass := List([1..n], i -> gens[i]*17971200/norm[i]);;
  if Sum(mass) <> 17971200 then Error("bad cyclic partition"); fi;
  for i in Filtered([1..n], i -> maximal[i]) do
    omit := Difference(cyc,s[i]);
    D := Sum(omit,k->mass[k]);
    Print("TOM row=",i," degree=",m[i][1]," |H|=",ord[i]," D=",D,
          " delta=",D/17971200," omitted [order,normalizer,mass]=",
          List(omit,k->[ord[k],norm[k],mass[k]]),"\n");
    if m[i][1]=2925 and D<>4921344 then Error("line control"); fi;
  od;
elif LoadPackage("ctbllib") <> fail then
  t := CharacterTable(name);;
  chars := PrimitivePermutationCharacters(t);;
  if chars=fail then
    Print("No primitive characters; maximal table identifiers: ",Maxes(t),"\n");
  else
    for ch in chars do
      z := Filtered([1..NrConjugacyClasses(t)],i->ch[i]=0);
      D := Sum(z,i->SizesConjugacyClasses(t)[i]);
      Print("CHAR degree=",ch[1]," D=",D," delta=",D/Size(t),
            " omitted=",ClassNames(t){z}," sizes=",SizesConjugacyClasses(t){z},"\n");
      if ch[1]=2925 and D<>4921344 then Error("line control"); fi;
    od;
  fi;
else
  Print("Neither table library available\n");
fi;
QUIT;
'''
    p = subprocess.run([which("gap"), "-q", "-b", "-T"], input=program,
                       text=True, capture_output=True, timeout=260)
    print(p.stdout, p.stderr)
else:
    # Construct the Ree group on the 26-dimensional short-root ideal of
    # the F4 adjoint module over F2. These four generators are for 2F4(2),
    # not yet for its index-two derived subgroup.
    short = set(product((-1, 1), repeat=4))
    long = set()
    for i in range(4):
        for a in (-2, 2):
            v = [0]*4
            v[i] = a
            short.add(tuple(v))
    for i, j in combinations(range(4), 2):
        for a, b in product((-2, 2), repeat=2):
            v = [0]*4
            v[i], v[j] = a, b
            long.add(tuple(v))
    roots = short | long
    B = sorted(short)
    ix = {s:i for i,s in enumerate(B)}
    A = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
    def plus(u,v,k=1):
        return tuple(a+k*b for a,b in zip(u,v))
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))
    def h(r):
        z4 = r[0]
        z1 = (r[1]+z4)//2
        z2 = (r[2]+z4)//2+z1
        z3 = (r[3]+z4)//2+z2
        return ((z3&1)<<24) | ((z4&1)<<25)
    def X(r):
        T = []
        for i,s in enumerate(B):
            y = 1<<i
            if s == tuple(-v for v in r):
                y ^= h(r) ^ (1<<ix[r])
            elif s != r:
                p = 0
                while plus(s,r,-p-1) in roots:
                    p += 1
                j = 1
                while (u := plus(s,r,j)) in roots:
                    if comb(p+j,j)&1:
                        assert u in ix
                        y ^= 1<<ix[u]
                    j += 1
            T.append(y)
        for i,a in enumerate(A[2:]):
            y = 1<<(24+i)
            if (2*dot(r,a)//dot(a,a))&1:
                y ^= 1<<ix[r]
            T.append(y)
        return T
    I = [1<<i for i in range(26)]
    def act(T,v):
        y = 0
        while v:
            b = v & -v
            y ^= T[b.bit_length()-1]
            v ^= b
        return y
    def mul(*ts):
        T = I
        for U in ts:
            T = [act(T,v) for v in U]
        return T
    w = [mul(X(a),X(tuple(-x for x in a)),X(a)) for a in A]
    g = [mul(X(A[0]),X(A[3])),
         mul(X(A[1]),X(A[2]),X(plus(A[1],A[2]))),
         mul(w[0],w[3]), mul(w[1],w[2],w[1],w[2])]
    assert all(mul(T,T)==I for T in (g[0],g[2],g[3]))
    assert mul(g[1],g[1])!=I and mul(*([g[1]]*4))==I
    seed = 1<<ix[(2,0,0,0)]
    orbit = [seed]
    seen = {seed}
    for v in orbit:
        for T in g:
            u = act(T,v)
            if u not in seen:
                orbit.append(u)
                seen.add(u)
        if len(orbit)>10000:
            raise RuntimeError("unexpected highest-weight orbit")
    print("Constructed Ree module; highest-short-root orbit =",len(orbit))
    print("seed =",seed)
    for i,T in enumerate(g):
        print("generator",i,"columns in hex:", " ".join(format(v,"x") for v in T))
    print("Required line-control count:",N*Fraction(89,325))
```
