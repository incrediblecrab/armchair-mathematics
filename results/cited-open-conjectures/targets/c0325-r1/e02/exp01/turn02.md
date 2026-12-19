```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from math import comb

print("Seed ranges giving 32526 cases with equal numbers of 15-chord subsets per hexagon:",
      [(k,l,h) for l in range(16) for h in range(l,16)
       if 32526 % (s:=sum(comb(15,i) for i in range(l,h+1)))==0
       and (k:=32526//s)<=80])

# Enumerate projective point order types, then chirotopes of their 15 secants.
# Three secants with a shared endpoint have determinant fixed by point brackets.
# Only the determinants of perfect matchings of the six vertices are unknown.
def sx(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))

def relations(n):
    T=list(combinations(range(n),3))
    ix={t:i for i,t in enumerate(T)}
    def ref(*t):
        return sx(t)*(ix[tuple(sorted(t))]+1)
    rel=[]
    for a in range(n):
        for b,c,d,e in combinations([i for i in range(n) if i!=a],4):
            rel.append((ref(a,b,c),ref(a,d,e),-ref(a,b,d),ref(a,c,e),ref(a,b,e),ref(a,c,d)))
    return T,rel

def solve(template,rel,domain):
    v=[i for i,x in enumerate(template) if x is None]
    C={}
    for row in rel:
        rr=[abs(i)-1 for i in row]
        signs=[1 if row[k]*row[k+1]>0 else -1 for k in (0,2,4)]
        vs=tuple(sorted(set(i for i in rr if template[i] is None)))
        if vs not in C:
            C[vs]=set(product(domain,repeat=len(vs)))
        good=set()
        for vals in C[vs]:
            lu=dict(zip(vs,vals))
            t=[lu.get(i,template[i]) for i in rr]
            A,B,D=(signs[k]*t[2*k]*t[2*k+1] for k in range(3))
            if min(A,B,D)<0<max(A,B,D) or A==B==D==0:
                good.add(vals)
        if not good:
            return
        C[vs]=good
    ds={i:sorted(x[0] for x in C.get((i,),{(d,) for d in domain})) for i in v}
    v.sort(key=lambda i:(len(ds[i]),-sum(i in k and len(k)>1 for k in C)))
    done=set()
    rules=[]
    for i in v:
        done.add(i)
        rules.append([(k,c) for k,c in C.items() if len(k)>1 and i in k and done.issuperset(k)])
    ans=list(template)
    def visit(j):
        if j==len(v):
            yield tuple(ans)
        else:
            i=v[j]
            for x in ds[i]:
                ans[i]=x
                if all(tuple(ans[h] for h in k) in c for k,c in rules[j]):
                    yield from visit(j+1)
    yield from visit(0)

P,pr=relations(6)
fixed=[P.index(t) for t in ((0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(1,2,3))]
reor={}
for signs in product((-1,1),repeat=6):
    fac=tuple(signs[a]*signs[b]*signs[c] for a,b,c in P)
    reor[tuple(fac[i] for i in fixed)]=fac
assert len(reor)==64
def norm(p):
    f=reor[tuple(p[i] for i in fixed)]
    return tuple(a*b for a,b in zip(p,f))
perms=[]
for perm in permutations(range(6)):
    triples=[tuple(perm[i] for i in t) for t in P]
    perms.append([(P.index(tuple(sorted(t))),sx(t)) for t in triples])
allP=set(solve([1 if i in fixed else None for i in range(20)],pr,(-1,1)))
types=[]
while allP:
    p=min(allP)
    orbit={norm(tuple(p[i]*s for i,s in perm)) for perm in perms}
    assert orbit<=allP
    types.append((p,len(orbit)))
    allP-=orbit
print("Projective six-point types (reorientation normalized), orbit sizes:",[s for p,s in types],flush=True)

H=list(combinations(range(6),2))
T,hr=relations(15)
def chord_template(p):
    def bracket(t):
        return 0 if len(set(t))<3 else sx(t)*p[P.index(tuple(sorted(t)))]
    templ=[]
    for t in T:
        val=None
        for k in range(3):
            i,j,l=(H[t[(k+r)%3]] for r in range(3))
            common=set(i)&set(j)
            if common:
                a=common.pop()
                b=next(x for x in i if x!=a)
                c=next(x for x in j if x!=a)
                val=(1 if i[0]==a else -1)*(1 if j[0]==a else -1)*bracket((a,b,c))*bracket((*l,a))
                break
        templ.append(val)
    return templ

for p,s in types:
    templ=chord_template(p)
    ids=[i for i,x in enumerate(templ) if x is None]
    ch=Counter(tuple(c[i] for i in ids).count(0) for c in solve(templ,hr,(-1,0,1)))
    print("point brackets",''.join('+' if x==1 else '-' for x in p),
          "orbit",s,"secant chirotopes by number of extra concurrencies",sorted(ch.items()),flush=True)
```
