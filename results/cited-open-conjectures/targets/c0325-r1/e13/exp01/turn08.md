```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np

# Mark positions V_0,...,V_5 on the baseline, encoded in its five positive gaps.
V=np.array([[int(k<i) for k in range(5)] for i in range(6)],dtype=np.int32)
H=np.ones(5,dtype=np.int32)
Z=np.zeros(5,dtype=np.int32)
M2=list(combinations_with_replacement(range(5),2))
M3=list(combinations_with_replacement(range(5),3))
I2={v:i for i,v in enumerate(M2)}
I3={v:i for i,v in enumerate(M3)}
ix2=np.array([[I2[tuple(sorted((i,j)))] for j in range(5)] for i in range(5)])
ix3=np.array([[I3[tuple(sorted((i,)+u))] for u in M2] for i in range(5)])
def mul2(a,b):
    v=np.zeros(15,dtype=np.int32)
    np.add.at(v,ix2.ravel(),(a[:,None]*b).ravel())
    return v
def may(v):
    return not (np.any(v>0) ^ np.any(v<0))

# A point (s,i,a) lies on the support of slope 1 or m through mark i;
# the join to the infinity blue has column a. A seed is a same-slope-1
# pair joined through the infinity red of slope m. Thus m=N/D, D>0.
pts=[(s,i,a) for s in range(2) for i in range(6) for a in range(6) if a!=i]
P=len(pts)
he=[(V[a]-V[i] if s==0 else Z,V[a]-V[i] if s==1 else Z) for s,i,a in pts]
ca=[]; cb=[]; codes=[]
def equation(a,b,code):
    idx=len(codes); ca.append(a); cb.append(b); codes.append(code); return idx
def lin(a,b,code): return equation(mul2(a,H),mul2(b,H),code)
guard=[]
for k,(s,i,a) in enumerate(pts):
    A,B=he[k]; G=[]
    for d in range(6):
        w=V[a]-V[d]
        G.append(lin(A-w if s else A,B if s else B-w,("guard",k,d)))
    guard.append(G)
owner={}; opposite={}; seeds=[]
for k,l in combinations(range(P),2):
    s,i,a=pts[k]; u,j,b=pts[l]
    if s==u and i==j: continue
    dx=V[a]-V[b]; A=he[k][0]-he[l][0]; B=he[k][1]-he[l][1]
    row=[]
    # Centers 0..5 are baseline marks, 6 is horizontal infinity,
    # 7 and 8 are the slope-1 and slope-m reds at infinity.
    if a==b:
        row.append((a,equation(np.zeros(15,dtype=np.int32),np.zeros(15,dtype=np.int32),(k,l,a))))
    else:
        row.append((6,lin(A,B,(k,l,6))))
        if s==u:
            d=8 if not s else 7
            eq=lin(A if not s else A-dx,B-dx if not s else B,(k,l,d))
            opposite[k,l]=eq; row.append((d,eq))
            if s==0:
                sign=1 if a>b else -1
                seeds.append((k,l,sign*A,sign*dx))
        for d in range(6):
            if d in (a,b,i,j): continue
            U=V[b]-V[d]; W=V[a]-V[d]
            row.append((d,equation(mul2(he[k][0],U)-mul2(he[l][0],W),
                                   mul2(he[k][1],U)-mul2(he[l][1],W),(k,l,d))))
    owner[k,l]=row

ca=np.array(ca); cb=np.array(cb)
def times_var(C):
    ans=np.zeros((5,len(C),35),dtype=np.int16)
    for h in range(5): ans[h][:,ix3[h]]=C
    return ans
AC=times_var(ca); BC=times_var(cb)
def bits(n):
    while n:
        b=n&-n; n-=b; yield b.bit_length()-1
bseeds=[(k,l,e) for (k,l),e in opposite.items() if pts[k][0]==1]
stats={(p,pos):Counter() for p in range(3) for pos in (0,1)}
examples={}
for k0,l0,N,D in seeds:
    cells=[]
    if np.min(N)<0: cells.append(0)
    if np.max(N)>0 and np.max(D-N)>0: cells.append(1)
    if not cells: continue
    # Cubic coefficient vectors of D*F_0 + N*F_1, for F=F_0+m*F_1.
    C=np.zeros_like(AC[0])
    for h in range(5):
        if D[h]: C+=D[h]*AC[h]
        if N[h]: C+=N[h]*BC[h]
    mn=C.min(axis=1); mx=C.max(axis=1)
    ident=(mn==0)&(mx==0)
    maybe=ident|((mn<0)&(mx>0))
    good=[not np.any(ident[gs]) for gs in guard]
    adj=[0]*P; owners={}
    for (k,l),row in owner.items():
        if not (good[k] and good[l]): continue
        v=sum(1<<d for d,e in row if maybe[e])
        if v:
            adj[k]|=1<<l; adj[l]|=1<<k; owners[k,l]=v
    for p in range(3):
        if p in (pts[k0][1],pts[l0][1]) or not(adj[k0]>>l0&1): continue
        groups={(s,i):sum(1<<k for k,pt in enumerate(pts) if good[k] and pt[:2]==(s,i))
                for s in range(2) for i in range(6) if i!=p}
        for pos in cells:
            st=stats[p,pos]; st["first seeds"]+=1
            for k1,l1,e in bseeds:
                if not maybe[e] or p in (pts[k1][1],pts[l1][1]): continue
                chosen=(k0,l0,k1,l1)
                if not all(adj[k]>>l&1 for k,l in combinations(chosen,2)): continue
                st["two seeds"]+=1
                dom=[mask for base,mask in groups.items() if base not in [pts[k][:2] for k in chosen]]
                for k in chosen: dom=[mask&adj[k] for mask in dom]
                if not all(dom): continue
                counts=[0]*6
                for k in chosen: counts[pts[k][2]]+=1
                def visit(rem,used):
                    if not rem:
                        st["full"]+=1
                        unsafe=0
                        for k in used: unsafe|=1<<pts[k][2]
                        for k,l in combinations(sorted(used),2): unsafe|=owners[k,l]
                        if (unsafe|1<<p)==511:
                            st["all reds potentially unsafe"]+=1
                            examples.setdefault((p,pos),(tuple(pts[k] for k in used),list(N),list(D)))
                        return
                    idx=min(range(len(rem)),key=lambda i:rem[i].bit_count())
                    other=rem[:idx]+rem[idx+1:]
                    for k in bits(rem[idx]):
                        a=pts[k][2]
                        if a!=p and counts[a]>=4: continue
                        sub=[mask&adj[k] for mask in other]
                        if not all(sub): continue
                        counts[a]+=1; visit(sub,used+(k,)); counts[a]-=1
                visit(dom,chosen)
for key,st in sorted(stats.items()):
    print("p rank, positive cell",key,"distinguished-pair branch counts",dict(st),
          "example",examples.get(key),flush=True)
```
