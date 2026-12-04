```python
from pathlib import Path
src = r'''
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as Q
from math import comb
from scipy.optimize import linprog

def bits(x):
    while x:
        e=x&-x
        yield e
        x^=e
def m(s): return sum(1<<(int(c)-1) for c in s)
def lab(f): return '.'.join(str(e.bit_length()) for e in bits(f)) or '-'
def sub(f,g): return f&g==f
E=255
pairs=[17<<i for i in range(4)]
NB={x|y for x,y in combinations(pairs,2)}-{m('1357')}
def rank(f): return min(4,f.bit_count())-int(f in NB)
R0={f:rank(f) for f in range(256) if all(rank(f|e)>rank(f) for e in bits(E^f))}
four=set(map(m,'15 16 25 26'.split()))
two=set(map(m,'36 37'.split()))
def seed(extra):
    extra=set(map(m,extra.split()))
    return {f:(12 if r==4 else (10 if f==m('1256') else
            4*any(sub(l,f) for l in four)+2*int(f in extra or any(sub(l,f) for l in two)))
            if r==3 else 4*(f in four)+2*(f in two)) for f,r in R0.items()}

class Lattice:
    def __init__(self,R):
        self.R=R; self.top=max(R)
        self.above={f:tuple(g for g in R if sub(f,g)) for f in R}
        self.cover={f:tuple(g for g in self.above[f] if R[g]==R[f]+1) for f in R}
        self.mod={f:{} for f in R}
        for f,g in combinations(R,2):
            i=f&g
            if i in (f,g): continue
            j=min((a for a in self.above[f] if sub(g,a)),key=R.get)
            if R[f]+R[g]==R[i]+R[j]: self.mod[f][g]=self.mod[g][f]=i
    def close(self,S):
        cut=set()
        todo=list(S)+[self.top]
        while todo:
            f=todo.pop()
            if f in cut: continue
            todo.extend(g for g in self.above[f] if g not in cut)
            todo.extend(i for g,i in self.mod[f].items() if g in cut and i not in cut)
            cut.add(f)
        return frozenset(cut)
    def extend(self,C):
        assert self.close(C)==C and 0 not in C
        e=self.top+1
        T={}
        for f,r in self.R.items():
            if f in C: T[f|e]=r
            else:
                T[f]=r
                if all(g not in C for g in self.cover[f]): T[f|e]=r+1
        return T
    def interval(self,h,u,g):
        atoms=[a for a in self.cover[u] if sub(a,g)]
        B=h[g]-h[u]
        assert B>=0 and min(h[a] for a in atoms)>=h[u]
        rows=[f for f in self.above[u] if f not in (u,g) and sub(f,g) and h[f]>h[u]]
        w=[Q(0)]*len(atoms)
        if rows:
            A=[[int(sub(a,f)) for a in atoms] for f in rows]
            d=[h[f]-h[u] for f in rows]
            result=linprog([1]*len(atoms),A_ub=[[-x for x in row] for row in A],
                           b_ub=[-t for t in d],bounds=(0,None),method='highs')
            assert result.success
            rat=lambda x:Q(float(x)).limit_denominator(100000)
            w=list(map(rat,result.x))
            assert all(t<=sum(x*y for x,y in zip(row,w)) for row,t in zip(A,d))
            assert min(w)>=0
            if sum(w)>B:
                y=list(map(rat,-result.ineqlin.marginals))
                assert min(y)>=0 and all(sum(q*row[j] for q,row in zip(y,A))<=1
                                          for j in range(len(atoms)))
                v=sum(q*t for q,t in zip(y,d))
                assert v==sum(w)>B
                return None,(u,g,v,B,{f:q for f,q in zip(rows,y) if q})
        w[0]+=B-sum(w)
        assert min(w)>=0 and sum(w)==B
        return tuple((a,q) for a,q in zip(atoms,w) if q),None
    def check(self,h):
        good,bad={},[]
        for u in self.R:
            for g in self.above[u]:
                if u==g: continue
                w,c=self.interval(h,u,g)
                if c: bad.append(c)
                else: good[u,g]=w
        return good,bad
    def branches(self,c):
        u,g,v,B,y=c
        out=set()
        for n in range(2,len(y)+1):
            for S in combinations(y,n):
                s=sum(y[f] for f in S)
                if s<=1 or any(s-y[f]>1 for f in S): continue
                C=self.close((*S,g))
                if u not in C: out.add(C)
        return sorted((C for C in out if not any(D<C for D in out)),
                      key=lambda C:(len(C),sorted(C)))
    def cutname(self,C):
        return '+'.join(lab(f) for f in sorted(C) if not any(k!=f and sub(k,f) for k in C))
def vp(R,h):
    a=h[max(R)]
    v,p=a**3,comb(a-1,3)
    for f,r in R.items():
        t=h[f]
        if r==3: v-=t**3; p-=comb(t,3)
        if r==2:
            above=[h[g] for g in R if R[g]==3 and sub(f,g)]
            k=len(above); d=a+(k-1)*t-sum(above)
            v+=(k-1)*t**3-3*d*t*t
            p+=(1-d)*comb(t,2)+(k-1)*comb(t,3)
    return v,p
'''
path=Path.cwd()/'vamos_cut_experiment_v3.py'
path.write_text(src)
exec(compile(src,str(path),'exec'))
M=Lattice(R0)
for extra in ['157 245','157 258','1458 257']:
    h=seed(extra)
    good,bad=M.check(h)
    print("alternate core",extra,"VP",vp(R0,h),"good/bad",len(good),len(bad))
    bc=[]
    for c in bad:
        u,g,v,B,y=c
        choices=M.branches(c)
        print(" interval",lab(u),lab(g),"dual",[(lab(f),str(q)) for f,q in y.items()],
              "value",str(v),"budget",B,"minimal cuts",list(map(M.cutname,choices)))
        bc.append(choices)
    if not bc: continue
    for C in min(bc,key=len):
        N=Lattice(M.extend(C))
        hh={f:h[f&E] for f in N.R}
        good2,bad2=N.check(hh)
        print(" branch",M.cutname(C),"VP",vp(N.R,hh),"good/bad",len(good2),len(bad2),
              "failed intervals",[(lab(u),lab(g),str(v),B,len(N.branches(c)))
                                  for c in bad2 for u,g,v,B,y in [c]],flush=True)
```
