```python
from functools import lru_cache
from collections import Counter
import sympy as S
from sympy.polys.rings import ring

# Recheck the two final characteristic obstructions using *formal*
# output coefficients, retaining all algebraic-closure scalar choices.
def obstruction(p, k, N):
    R,x,y,t,u = ring("x,y,t,u", S.GF(p))
    A,T,U = ring("t,u", S.GF(p))
    target = (x*y)**k + ((x+1)*(y+1))**k
    width = k+1
    mask = (1 << width**2)-1
    need = sum(1 << (i+width*j) for i,j,_,_ in target)
    stats = Counter()
    feas = []

    # Saturating support at the edge would let higher terms wrap.
    # Instead use ordinary truncated supports, never reducing degrees.
    @lru_cache(maxsize=20000)
    def prod(a,b):
        s = 0
        while a:
            lo = a & -a
            h = lo.bit_length()-1
            i,j = h%width,h//width
            keep = sum(((1<<(width-i))-1) << (width*l) for l in range(width-j))
            s |= (b & keep) << h
            a -= lo
        return s

    for c in (1,2):
        @lru_cache(maxsize=30000)
        def polynomial(expr):
            if isinstance(expr,int):
                return (x,y,t,u)[expr]
            a,b,op=expr
            A0,B0=polynomial(a),polynomial(b)
            return A0*B0 if op else A0+B0

        seen=set()
        def screen(expr):
            q=polynomial(expr)
            key=tuple(sorted(q.items()))
            if key in seen:
                return
            seen.add(key)
            eq={}
            for (i,j,a,b),v in (q-target).items():
                eq.setdefault((i,j),A.zero)
                eq[i,j] += A.term_new((a,b),v)
            fs=[f for f in eq.values() if f]
            if any(f.is_ground for f in fs):
                return
            stats[c,"nonground"]+=1
            if c==1:
                g=A.zero
                for f in fs:
                    g=g.gcd(f)
                    if g.is_ground and g:
                        return
                feas.append((c,key,str(g)))
            else:
                gb=S.groebner([f.as_expr() for f in fs],*A.symbols,modulus=p)
                if not any(f.is_ground and not f.is_zero for f in gb.polys):
                    feas.append((c,key,str(list(gb))))

        L=2+c
        ms=[2,1<<width]+[1]*c
        exprs=list(range(L))
        def go(roots,J,I,O):
            n=len(ms)
            if roots.bit_count()==1 and ms[-1]&need==need:
                screen(exprs[-1])
            if n==N:
                return
            for j in range(J,n):
                for i in range(I if j==J else 0,j+1):
                    rr=(roots & ~((1<<i)|(1<<j))) | (1<<n)
                    if rr.bit_count()>N-n:
                        continue
                    for op in range(O if (j,i)==(J,I) else 0,2):
                        v=prod(ms[i],ms[j]) if op else ms[i]|ms[j]
                        if n+1==N and v&need!=need:
                            continue
                        ms.append(v)
                        exprs.append((exprs[i],exprs[j],op))
                        # Distinct gates in increasing (max input,
                        # min input,op) order. Duplicate wirings merge.
                        go(rr,j,i,op+1)
                        ms.pop()
                        exprs.pop()
        go((1<<L)-1,0,0,0)
        print("p,N,c",p,N,c,"distinct outputs after support",len(seen),
              "without ground obstruction",stats[c,"nonground"],
              "feasible",len(feas),flush=True)
        polynomial.cache_clear()
    # c=0 has zero constant coefficient. With c>=3 the excess
    # N+1-2L is <=0 at N=9 and <=1 at N=10, so each visible
    # leaf has <=1 resp. <=2 paths to the root, less than k.
    assert not feas, feas[:1]

obstruction(3,2,9)
obstruction(2,3,10)
```
