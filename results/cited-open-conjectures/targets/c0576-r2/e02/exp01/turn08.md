```python
from itertools import combinations, permutations
from collections import Counter
import sympy as s

# Homogenize at d=1 and sort r. The farthest vertices certify exactly
# which rays can have reduced square zero, without a classification theorem.
for n in (3,6):
    u=s.eye(n)
    rows=[(u[i+1,:]-u[i,:],0) for i in range(n-1)]+[(-u[n-1,:],0)]
    rows.append((u[0,:]+u[1,:],1))
    if n==6: rows.append((sum((u[i,:] for i in range(5)),s.zeros(1,n)),2))
    vs=set()
    for active in combinations(rows,n):
        A=s.Matrix.vstack(*(v for v,b in active))
        if not A.det(): continue
        x=A.inv()*s.Matrix([b for v,b in active])
        if all((v*x)[0]<=b for v,b in rows): vs.add(tuple(x))
    assert all(sum(t*t for t in x)<=1 for x in vs)
    iso=[]
    for x in sorted(vs):
        if sum(t*t for t in x)==1:
            k=s.ilcm(*(v.q for v in x))
            iso.append((k,tuple(k*v for v in x)))
    print("sorted central cone",n,"vertices",len(vs),"isotropic (k;f)",iso)

    # In the nonsorted coordinates, quadratic Cremona permutes the finite
    # list of nonnegative linear forms. It preserves reduced Q, and applying
    # it to the three largest entries decreases d when their sum exceeds d.
    d,*r=s.symbols('d:'+str(n+1))
    forms=set(r)
    forms.update(d-r[i]-r[j] for i,j in combinations(range(n),2))
    forms.update(2*d-sum(r[i] for i in J) for J in combinations(range(n),5))
    v=d-sum(r[:3]); sub=dict(zip([d]+r,[d+v]+[x+v for x in r[:3]]+r[3:]))
    assert {s.expand(F.xreplace(sub)) for F in forms}==forms
    QQ=lambda d,r:((d-1)*(d-2)-sum(x*(x-1) for x in r))/2
    assert s.expand(QQ(d,r).xreplace(sub)-QQ(d,r))==0
    generators=[(1,tuple(0 for _ in r))]+[(min(i,3),tuple(int(j<i) for j in range(n))) for i in range(1,n+1)]
    dot=lambda a,b:a[0]*b[0]-sum(x*y for x,y in zip(a[1],b[1]))
    assert all(QQ(s.Integer(k),f)>=0 for k,f in generators)
    zeros=[(i,j) for i in range(n+1) for j in range(i,n+1) if dot(generators[i],generators[j])<1]
    assert zeros==[(1,1)]
    print("Cremona permutes",len(forms),"tests; terminal generators",len(generators),"only subunit pairing",zeros)

E=frozenset(range(1,8))
P=list(map(frozenset,combinations(sorted(E),2)))
tri=sorted({frozenset((i,j,i^j)) for i,j in P},key=sorted)
H=tri+[E-t for t in tri]
for T in (tri[0],E-tri[0]):
    I=[i for i,k in enumerate(P) if k<=T]; O=[i for i in range(21) if i not in I]
    pen={i:[j for j,A in enumerate(H) if P[i]<=A] for i in range(21)}
    vis={k:{i:j for j in pen[k] for i in I if P[i]<=H[j]} for k in O}
    pair=lambda k,v: (not (P[k]&P[v]&T) and any(P[k]|P[v]<=A and len(A&T)==2 for A in H)
                      and all(vis[k][i]==vis[v][i] for i in vis[k].keys()&vis[v].keys()))
    stats=Counter(); maxmult=0
    def visit(S,rest,w):
        global maxmult
        m=[sum(i in vis[k] for k in S) for i in I]
        assert sum(t*(t-1)//2 for t in m)==len(S)*(len(S)-1)//2
        maxmult=max(maxmult,max(m))
        # For m>=2 the common marked plane contains two weight-two
        # lines, so b>=4 from its point or empty flag, hence c=b-2>=2.
        assert all(t<=3 for t in m)
        stats[len(S)]+=1
        for t,k in enumerate(rest):
            w2=w if P[k]&T else w&P[k]
            if w2 and all(pair(k,v) for v in S): visit(S+[k],rest[t+1:],w2)
    visit([],O,E-T)
    print("T",sorted(T),"support counts without symmetry",dict(sorted(stats.items())),"largest multiplicity",maxmult)

# Universal polarized identity, independent of the number of planes through
# an inner line: add the lift F=(k;f) to D and extract the mixed cubic D^2 F.
c,f,k,h,a,B,g,N,es,esq,delta=s.symbols('c f k h a B g N es esq delta')
# N noncentral planes through an inner line; es=sum(e_H), esq=sum(e_H^2).
inner=-(N*c*c+2*c*es+esq)*f-(-N*f*c*c+2*(2-N*c-es)*c*f+2*N*c*c*f)
assert s.expand(inner+4*c*f+esq*f)==0
assert s.expand(k*((h+2)**2-h**2)-4*k*(h+1))==0
# For each selected exterior line, its net contribution to 4(kd-sum r_i f_i)
# is -4(k-sum_visible f_i), exactly its contribution to D^2 F.
# Only unmarked increments and exterior lines of weight one leave remainders.
patterns=((),(1,),(1,1),(2,))
print("inner residual sum(e^2)-4*delta by nonzero increment pattern:",
      {e:sum(v*v for v in e)-4*int(2 in e) for e in patterns})
print("D^2 F = 4*(k*d-r.f) - sum_inner f_i*(sum(e_H^2)-4*delta_i)"
      " - sum_outer[c_K=1] (k-sum_visible f_i)")
```
