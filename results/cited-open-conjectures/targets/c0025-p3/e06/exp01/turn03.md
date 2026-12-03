```python
from fractions import Fraction as F
from collections import Counter, defaultdict
from math import factorial, lcm, prod
from shutil import which
from pathlib import Path
import subprocess

# Some installations have Magma's ATLAS tables without GAP.
if which("magma"):
    src = r'''
for name in ["Th","Ly"] do
  T := CharacterTable(name);
  C := ClassesData(T);
  N := &+[c[2] : c in C];
  assert #[c : c in C | c[1] eq 2] eq 1;
  D := 0;
  count := AssociativeArray();
  for c in C do
    o := c[1]; s := c[2];
    if not IsDefined(count,o) then count[o] := 0; end if;
    count[o] +:= 1;
    if IsOdd(N div s) then
      print name,o,count[o],s,N div s;
      D +:= s;
    end if;
  end for;
  print name,N,D,D/N,325*D-89*N;
end for;
quit;
'''
    r = subprocess.run(["magma","-b"], input=src, text=True, capture_output=True, timeout=90)
    print(r.stdout, r.stderr)

# Independent 2-local computation for Ly. H=C_Ly(z)=2.A11.
# Count the even-order elements of Ly exactly by their unique involution power.
def parts(n, m=1):
    if n == 0:
        yield ()
    for k in range(m, n+1):
        for rest in parts(n-k,k):
            yield (k,)+rest

hsize = factorial(11)
gsize = 2**8*3**7*5**6*7*11*31*37*67
degree = gsize//hsize
even = 0
odd_hit_upper = F()
by_order = defaultdict(F)
for a in parts(11):
    if (11-len(a)) % 2:
        continue
    mult = Counter(a)
    n = lcm(*a)
    s = hsize//prod(j**b*factorial(b) for j,b in mult.items())
    if n%2 == 0:
        # A lift doubles the order iff the involution pi^(n/2)
        # has 2 mod 4 transpositions in the Schur double cover.
        k = sum(j//2 for j in a if (n//j)%2)
        assert k%2 == 0
        if k%4 == 2:
            even += 2*s
        continue
    even += s  # exactly one of the two lifts has order 2n
    # Involutions in H centralizing the unique odd lift: z, and both
    # lifts of each commuting permutation of cycle shape 2^4 1^3.
    p = Counter({0:1})
    for j,b in mult.items():
        q = Counter()
        for u,w in p.items():
            for i in range(b//2+1):
                k = u+i*j
                if k <= 4:
                    q[k] += w*factorial(b)*j**i//(factorial(b-2*i)*factorial(i)*2**i)
        p = q
    local_fix = 1 + 2*p[4]
    by_order[n] += F(s,hsize*local_fix)
    odd_hit_upper += F(s,hsize*local_fix)

# The upper bound counts (odd element, fixed involution) flags with weight
# 1/local_fix instead of 1/actual_fix. actual_fix >= local_fix.
print("Ly degree",degree,"|G|",gsize,"|H|",hsize)
print("even-order elements:",even*degree,"fraction",F(even,hsize))
print("odd hit upper bounds by order:",sorted(by_order.items()))
lb = 1 - F(even,hsize) - odd_hit_upper
print("Ly lower bound for delta",lb,"difference from benchmark",lb-F(89,325))
print("Odd-order fraction exactly",1-F(even,hsize))
```

