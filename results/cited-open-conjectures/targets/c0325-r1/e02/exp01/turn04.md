```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

def parity(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))

def cross(p,q):
    a,b,c=p
    d,e,f=q
    return (b*f-c*e,c*d-a*f,a*e-b*d)

def det(p,q,r):
    return sum(x*y for x,y in zip(cross(p,q),r))

P=list(combinations(range(6),3))
E=list(combinations(range(6),2))
T=list(combinations(range(15),3))
pi={t:i for i,t in enumerate(P)}
ei={t:i for i,t in enumerate(E)}
ti={t:i for i,t in enumerate(T)}
matching=[t for t in T if len({v for i in t for v in E[i]})==6]
mi={t:i for i,t in enumerate(matching)}
assert len(matching)==15

# Express all perfect-matching determinants as bilinear forms in points 4,5.
# Any four projective points in general position can be sent to this frame.
# Changes of lifts and of frame multiply all 15 determinants by one common
# nonzero scalar, so their linear relations and sign-pattern bound apply.
basis=((1,0,0),(0,1,0),(0,0,1))
coef=[[] for _ in matching]
for x,y in product(basis,repeat=2):
    pts=(*basis,(1,1,1),x,y)
    H=[cross(pts[a],pts[b]) for a,b in E]
    for v,(i,j,k) in zip(coef,matching):
        v.append(det(H[i],H[j],H[k]))
coef=list(map(tuple,coef))
def neg(v):
    return tuple(-x for x in v)
def sub(v,w):
    return tuple(a-b for a,b in zip(v,w))
lookup={w:(i,s) for i,v in enumerate(coef) for s,w in ((1,v),(-1,neg(v)))}
assert len(lookup)==30
zero=(0,)*9
def find_potentials(l):
    if len(l)==6:
        ids=[lookup[sub(x,y)][0] for x,y in combinations(l,2)]
        if len(set(ids))==15:
            return l
    else:
        for v in lookup:
            if all(sub(x,v) in lookup for x in l):
                ans=find_potentials(l+[v])
                if ans is not None:
                    return ans
    return None

pot=find_potentials([zero,coef[0]])
assert pot is not None, "Matching forms are not the anticipated A5 differences"
diff=[lookup[sub(x,y)] for x,y in combinations(pot,2)]
pairs=list(combinations(range(6),2))
vectors=set()
for k in range(1,7):
    for ranks in product(range(k),repeat=6):
        if len(set(ranks))!=k:
            continue
        v=[0]*15
        for (i,s),(a,b) in zip(diff,pairs):
            v[i]=s*((ranks[a]>ranks[b])-(ranks[a]<ranks[b]))
        vectors.add(tuple(v))
assert len(vectors)==4683
print("Exact potential indices/signs:",[lookup[x] for x in pot[1:]],"weak orders:",len(vectors),flush=True)

point_types=["+++++-----+---------","+++++-----+--------+",
             "+++++-----+-------++","+++++-----++----++++"]
fixed=[pi[t] for t in ((0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(1,2,3))]
reor={}
for signs in product((-1,1),repeat=6):
    fac=tuple(signs[a]*signs[b]*signs[c] for a,b,c in P)
    reor[tuple(fac[i] for i in fixed)]=(fac,signs)

def chord_template(p):
    def br(t):
        return parity(t)*p[pi[tuple(sorted(t))]] if len(set(t))==3 else 0
    out=[]
    for t in T:
        val=None
        for k in range(3):
            e,f,g=(E[t[(k+r)%3]] for r in range(3))
            common=set(e)&set(f)
            if common:
                a=common.pop()
                b,=set(e)-{a}
                c,=set(f)-{a}
                val=parity((a,b))*parity((a,c))*br((a,b,c))*br((*g,a))
                break
        out.append(val)
    return out

rows=[]
for a in range(15):
    for b,c,d,e in combinations([i for i in range(15) if i!=a],4):
        row=((a,b,c),(a,d,e),(a,b,d),(a,c,e),(a,b,e),(a,c,d))
        if any(tuple(sorted(t)) in mi for t in row):
            rows.append(tuple((ti[tuple(sorted(t))],parity(t)) for t in row))

def consistent(p):
    ch=chord_template(p)
    unknown={ti[t]:i for i,t in enumerate(matching)}
    C={}
    for row in rows:
        keys=tuple(sorted({unknown[i] for i,s in row if i in unknown}))
        if keys not in C:
            C[keys]=set(product((-1,0,1),repeat=len(keys)))
        good=set()
        for v in C[keys]:
            m=dict(zip(keys,v))
            h=[s*(m[unknown[i]] if i in unknown else ch[i]) for i,s in row]
            w=(h[0]*h[1],-h[2]*h[3],h[4]*h[5])
            if min(w)<0<max(w) or w==(0,0,0):
                good.add(v)
        C[keys]=good
    rules=sorted(C.items(),key=lambda z:(len(z[1])/3**len(z[0]),len(z[0])))
    return {v for v in vectors if all(tuple(v[i] for i in k) in S for k,S in rules)}

def stabilizer(p):
    acts=[]
    for perm in permutations(range(6)):
        ts=[tuple(perm[i] for i in t) for t in P]
        pp=tuple(parity(t)*p[pi[tuple(sorted(t))]] for t in ts)
        fac,signs=reor[tuple(pp[i] for i in fixed)]
        if tuple(x*y for x,y in zip(fac,pp))!=p:
            continue
        ep=[tuple(perm[i] for i in e) for e in E]
        es=[ei[tuple(sorted(e))] for e in ep]
        re=np.prod(signs).item()
        act=[]
        for t in matching:
            h=tuple(es[i] for i in t)
            a,b,c=t
            act.append((mi[tuple(sorted(h))],re*parity(h)*parity(ep[a])*parity(ep[b])*parity(ep[c])))
        acts.append(act)
    return acts

for j,ss in enumerate(point_types):
    p=tuple(1 if x=='+' else -1 for x in ss)
    unseen=consistent(p)
    acts=stabilizer(p)
    print("Point type",j,"automorphisms",len(acts),"completions",len(unseen),flush=True)
    reps=[]
    while unseen:
        v=min(unseen)
        orb={tuple(s*v[i] for i,s in act) for act in acts}
        assert orb<=unseen
        unseen-=orb
        code=sum((x+1)*3**i for i,x in enumerate(v))
        reps.append((code,len(orb)))
    print("Representatives (ternary code, orbit size):",reps,flush=True)
```
