```python
from itertools import combinations, product
from collections import Counter

# Rebuild the design. Verify the incidence properties needed to combine an
# empty-flag mass distribution with a mass distribution on [x,E], x in X.
T=frozenset((0,1,2,3,4,25))
E=frozenset(range(26))
def add(x,y): return (x%5+y%5)%5+5*((x//5+y//5)%5)
def mul(x,y):
    a,b,c,d=x%5,x//5,y%5,y//5
    return (a*c+2*b*d)%5+5*((a*d+b*c)%5)
gens=[[add(x,t) for x in range(25)]+[25] for t in (1,5)]
gens += [[mul(x,t) for x in range(25)]+[25] for t in range(1,25)]
gens += [[25]+[next(y for y in range(1,25) if mul(x,y)==1) for x in range(1,25)]+[0]]
planes={T}; todo=[T]
while todo:
    H=todo.pop()
    for g in gens:
        J=frozenset(g[x] for x in H)
        if J not in planes: planes.add(J); todo.append(J)
def pairs(S): return [frozenset(i) for i in combinations(sorted(S),2)]
edges=pairs(T)
pencil={i:[H for H in planes if i<=H] for i in pairs(E)}
assert all(len(hs)==6 for hs in pencil.values())
assert all(set.union(*(set(H-i) for H in hs))==E-i for i,hs in pencil.items())
def matching(X): return frozenset(H&T for H in pencil[X] if len(H&T)==2)
K=frozenset((5,20))
Xs=[Y for Y in pairs(E-T) if matching(Y)==matching(frozenset((6,21)))]
inc=Counter(); kcuts=Counter()
for X in Xs:
    if not X&K:
        # [empty,E] cannot supply T, X and K of total demand h+3.
        kcuts["three disjoint demands"]+=1
    else:
        H,=[H for H in planes if X|K<=H]
        assert len(H&T)<=1
        # [X intersect K,H] gives b>=3, [T intersect H,E] gives b<=2.
        kcuts["common-plane squeeze"]+=1
    for x in X:
        Hx={i:next(H for H in pencil[i] if x in H) for i in edges}
        assert len(set(Hx.values()))==15
        for z in E-{x}:
            S=[i for i in edges if z in Hx[i]]
            if z in T:
                assert set(S)=={i for i in edges if z in i}
                inc["star",len(S)]+=1
            else:
                assert sum(map(len,S))==len(set().union(*S))
                inc["matching",len(S)]+=1
print("X count",len(Xs),"height-one K obstructions",dict(kcuts))
print("contracted label incidence over both endpoints",sorted(inc.items()))

# Compare the full logged cubic and Euler polynomial to their local
# gap-two reduction. k=6 planes per pair, five exterior for a central pair.
def C2(t): return t*(t-1)//2
def C3(t): return t*(t-1)*(t-2)//6
def line(a,c,B):
    return -3*(a-B)*c*c-10*c**3,(1-a+B)*C2(c)-10*C3(c+1)
configs=0
for h in range(3,9):
    a=h+2
    VX,QX=line(a,2,12)
    assert (a**3-h**3-6*2**3+VX,C3(a-1)-C3(h)+QX)==(6*h*h,C2(h-1))
    for c in range(h+1):
        for mandatory in (False,True):
            for incs in product(range(3),repeat=5):
                if sum(incs)>2 or (mandatory and incs[0]!=2): continue
                bs=[c+j for j in incs]
                V,Q=line(a,c,h+sum(bs))
                V-=sum(b**3 for b in bs); Q-=sum(C3(b) for b in bs)
                if mandatory:
                    # Already counted height 2 on this X-plane; increasing
                    # it by c also increases B_X by c in the line formula.
                    V+=8+12*c; Q+=c
                opt=int(not mandatory and 2 in incs); v=c+opt
                assert V==-6*v*v-2*opt-(3*c+1)*incs.count(1)
                assert Q==-C2(v)
                configs+=1
print("local cubic/Euler identities checked",configs)

# Independently enumerate all negative-score multiplicity shapes in the
# strict volume window sum(v^2)<h^2. Find explicit Lemma 3.1 separators:
# sum u_i(u_i+1)<=k(k+3) but sum u_i v_i>kh. Use quadratic Cremona
# reduction, tracking the pullback of each test in the original coordinates.
import numpy as np
def separator(h,vs):
    v=np.array([h]+list(vs)+[0]*(15-len(vs)),dtype=np.int64)
    A=np.eye(16,dtype=np.int64)
    for _ in range(80):
        order=[0]+sorted(range(1,16),key=lambda j:-v[j])
        v=v[order]; A=A[order]
        for s in range(1,16):
            if v[s]<0:
                row=A[s]
                k=int(row[0]); u=[-int(j) for j in row[1:]]
                if k>=0 and min(u)>=0 and sum(t*(t+1) for t in u)<=k*(k+3) and sum(t*q for t,q in zip(u,vs))>k*h:
                    return k
        if v[1]+v[2]+v[3]<=v[0]: break
        d=v[0]-sum(v[1:4]); w=A[0]-A[1:4].sum(axis=0)
        v[:4]+=d; A[:4]+=w
    return None
for h in range(3,9):
    stats=Counter()
    def visit(vs,lim,sq,score):
        if score>C2(h-1):
            stats[separator(h,vs)]+=1
        if len(vs)==15: return
        for j in range(1,lim+1):
            if sq+j*j>=h*h: break
            visit(vs+(j,),j,sq+j*j,score+C2(j))
    visit((),h,0,0)
    print("h",h,"strict-window shapes",sum(stats.values()),"separators by degree",stats)
```
