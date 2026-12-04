```python
from itertools import combinations
from fractions import Fraction as Q
from math import comb
from scipy.optimize import linprog

def bits(x):
    while x:
        e = x & -x
        yield e
        x ^= e

def m(s):
    return sum(1 << (int(c)-1) for c in s)

def lab(x):
    return ".".join(str(e.bit_length()) for e in bits(x)) or "-"

def sub(x,y):
    return x & y == x

E = 255
pairs = [17 << i for i in range(4)]
nonbases = {x|y for x,y in combinations(pairs,2)} - {m("1357")}
def rk(x):
    return min(4,x.bit_count()) - int(x in nonbases)
R = {x:rk(x) for x in range(256)
     if all(rk(x|e)>rk(x) for e in bits(E^x))}

def extend(R,A,B):
    e = max(R)+1
    assert R[A]==R[B]==3 and R[A&B]<2
    cut = {A,B,max(R)}
    T = {}
    for f,r in R.items():
        if f in cut:
            T[f|e] = r
        else:
            T[f] = r
            if not any(sub(f,g) and R[g]==r+1 for g in cut):
                T[f|e] = r+1
    return T

four = set(map(m,("15","16","25","26")))
two = set(map(m,("36","37")))
special = set(map(m,("245","1458")))
h = {}
for f,r in R.items():
    if r==4: h[f]=12
    elif r==3:
        h[f] = (10 if f==m("1256") else
                4*any(sub(l,f) for l in four) +
                2*int(f in special or any(sub(l,f) for l in two)))
    elif r==2: h[f] = 4*(f in four)+2*(f in two)
    else: h[f]=0

def VP(R,h):
    a=h[max(R)]
    V,P=a**3,comb(a-1,3)
    for f,r in R.items():
        t=h[f]
        if r==3:
            V-=t**3
            P-=comb(t,3)
        if r==2:
            above=[h[g] for g in R if R[g]==3 and sub(f,g)]
            k=len(above)
            delta=a+(k-1)*t-sum(above)
            V+=(k-1)*t**3-3*delta*t*t
            P+=(1-delta)*comb(t,2)+(k-1)*comb(t,3)
    return V,P

def check(R,h):
    good,bad={},{}
    for u in R:
        for g in R:
            if u==g or not sub(u,g): continue
            B=h[g]-h[u]
            atoms=[f for f in R if R[f]==R[u]+1 and sub(u,f) and sub(f,g)]
            assert sum(f^u for f in atoms)==g^u and all(
                (i&j)==u for i,j in combinations(atoms,2))
            assert all(h[f]>=h[u] for f in atoms) and B>=0
            rows=[f for f in R if f not in (u,g) and sub(u,f) and sub(f,g)
                  and h[f]>h[u]]
            w=[Q(0)]*len(atoms)
            if rows:
                A=[[int(sub(i,f)) for i in atoms] for f in rows]
                d=[h[f]-h[u] for f in rows]
                res=linprog([1]*len(atoms),A_ub=[[-x for x in row] for row in A],
                            b_ub=[-t for t in d],bounds=(0,None),method="highs")
                assert res.success
                rat=lambda x: Q(float(x)).limit_denominator(100000)
                w=list(map(rat,res.x))
                assert min(w)>=0 and all(sum(x*y for x,y in zip(row,w))>=t
                                         for row,t in zip(A,d))
                if sum(w)>B:
                    y=list(map(rat,-res.ineqlin.marginals))
                    assert min(y)>=0 and all(sum(q*row[j] for q,row in zip(y,A))<=1
                                              for j in range(len(atoms)))
                    v=sum(q*t for q,t in zip(y,d))
                    assert v==sum(w)>B
                    bad[u,g]=(v,B,[(lab(f),str(q)) for f,q in zip(rows,y) if q])
                    continue
            w[0]+=B-sum(w)
            assert min(w)>=0 and sum(w)==B
            good[u,g]=tuple(zip(atoms,w))
    return good,bad

T=extend(R,m("357"),m("1458"))
for name,S in [("original",R),("cut extension",T)]:
    heights={f:h[f&E] for f in S}
    good,bad=check(S,heights)
    print(name,"flats",[sum(v==i for v in S.values()) for i in range(5)],
          "VP",VP(S,heights),"intervals",len(good)+len(bad),"failed",len(bad))
    for (u,g),cert in bad.items():
        print(" ",lab(u),lab(g),cert)

# Look for a cut that *no* further rank-preserving extension can break.
# If two original planes share an old line, their closures intersect in
# precisely the closure of that line in every rank-preserving extension.
p=m("5")
planes=list(map(m,("1256","245","1458","357","356")))
demand=sum(Q(h[f]-h[p],2) for f in planes)
print("five half-weight planes",[(lab(f),h[f]) for f in planes],
      "demand",str(demand),"budget",h[E]-h[p])
assert all(R[f]==3 and sub(p,f) for f in planes)
blocked=0
for triple in combinations(planes,3):
    forced=[]
    for f,g in combinations(triple,2):
        k=next(i for i in triple if i not in (f,g))
        L=f&g
        if R[L]==2 and (L&k)==p:
            forced.append((lab(f),lab(g),lab(L),lab(k)))
    if forced: blocked+=1
    print("triple",tuple(map(lab,triple)),"blocking pair/line/third",forced[:1])
print("universally blocked triples",blocked,"of",comb(len(planes),3),
      "extension-proof obstruction",blocked==10 and demand>h[E]-h[p])
```
