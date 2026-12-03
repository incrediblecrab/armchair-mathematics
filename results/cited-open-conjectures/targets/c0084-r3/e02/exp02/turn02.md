```python
from collections import Counter, defaultdict

# Independent full-group computation: BFS lengths, subword ideals, and y*x^{-1}
# as an affine transformation. No string count is used to decide positivity.
roots = ((2,-1),(-3,2),(-1,1),(1,0),(3,-1),(0,1))
U = ((1,0),(0,1),(1,3),(2,3),(1,1),(1,2))
I = (1,0,0,1)
def mm(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def mv(A,x,y):
    a,b,c,d=A
    return a*x+b*y,c*x+d*y
R = [(1-x*a,-x*b,-y*a,1-y*b) for (a,b),(x,y) in zip(roots,U)]
S = [R[5],R[0],R[1]]
F = [I]
for v in F:
    for s in S[1:]:
        f=mm(s,v)
        if f not in F: F.append(f)
assert len(F)==12
prod = [[F.index(mm(a,b)) for b in F] for a in F]
inv = [p.index(0) for p in prod]
ridx = {F.index(A):k for k,A in enumerate(R)}
sidx = [F.index(A) for A in S]
def left(k,g):
    x,y,v=g
    x,y=mv(S[k],x,y)
    return (x+1,y+2,prod[sidx[k]][v]) if k==0 else (x,y,prod[sidx[k]][v])
def bits(B):
    while B:
        t=B&-B
        yield t.bit_length()-1
        B^=t

E=[(0,0,0)]
idx={E[0]:0}
L=[0]
parent=[None]
for h,g in enumerate(E):
    if L[h]==60: break
    for k in range(3):
        q=left(k,g)
        if q not in idx:
            idx[q]=len(E)
            E.append(q)
            L.append(L[h]+1)
            parent.append((k,h))
edge=[[idx.get(left(k,g),-1) for g in E] for k in range(3)]
ideal=[1]
for k,h in parent[1:]:
    B=ideal[h]
    C=B
    for j in bits(B):
        a=edge[k][j]
        assert a>=0
        C|=1<<a
    ideal.append(C)

cosets=defaultdict(list)
for h,(x,y,v) in enumerate(E): cosets[x,y].append(h)
maxat={}
for p,c in cosets.items():
    if len(c)==12:
        h=max(c,key=L.__getitem__)
        assert sum(L[j]==L[h] for j in c)==1 and L[h]==min(L[j] for j in c)+6
        maxat[p]=h
M=sorted(maxat.values())
mask=sum(1<<h for h in M)
adj,eligible,discarded={},{},{}
for h in M:
    x,y,v=E[h]
    A=[0]*6
    Umax=hidden=0
    for j,(z,t,f) in enumerate(E):
        vf=prod[f][inv[v]]
        if vf not in ridx: continue
        k=ridx[vf]
        a,b=mv(F[vf],x,y)
        u1,u2=U[k]
        if u1*(t-b)!=u2*(z-a): continue
        A[k]|=1<<j
        if L[j]>L[h] and (z,t) in maxat:
            m=maxat[z,t]
            if j==m: Umax|=1<<j
            else: hidden|=1<<m
    adj[h]=tuple(A)
    eligible[h]=Umax
    discarded[h]=hidden

def word(h):
    s=''
    while h:
        k,h=parent[h]
        s+=str(k)
    return s
tot=Counter()
records=[]
for w in M:
    if all(edge[k][w]>=0 and L[edge[k][w]]<L[w] for k in (1,2)): continue
    D=ideal[w]
    maxima=list(bits(D&mask))
    assert D.bit_count()==12*len(maxima)
    count={h:tuple((D&B).bit_count() for B in adj[h]) for h in maxima}
    assert all(sum(c)>=L[w] for c in count.values())
    pos=sum(1<<h for h,c in count.items() if sum(c)>L[w])
    posdown=0
    for h in bits(pos): posdown|=ideal[h]
    zeros=D&mask&~pos
    need=zeros&posdown
    T=(1,len(maxima),zeros.bit_count(),need.bit_count())
    for b in (24,40,60):
        if L[w]<=b:
            for a,n in enumerate(T): tot[b,a]+=n
    for x in bits(need):
        above=sum(1<<z for z in bits(pos) if ideal[z]&(1<<x))
        nbs=eligible[x]&D
        assert (nbs&pos)&~above==0
        hidden=discarded[x]&above
        z=next(bits(hidden or (above&~nbs) or above))
        records.append((w,x,z,nbs,pos,count,D.bit_count(),bool(hidden)))

print("Full-group ball:",len(E),"maximal lifts:",len(M))
for b in (24,40,60):
    print(b,"tested tops, pairs, zeros, need:",tuple(tot[b,a] for a in range(4)))
print("Directions:",U)
for w,x,z,nbs,pos,count,size,hidden in records:
    print("TOP",E[w][:2],"L",L[w],"word",word(w),"|I|",size,
          "positive literal neighbors",(nbs&pos).bit_count(),"discarded witness",hidden)
    for label,h in [('x',x),('z',z)]+[('neighbor',j) for j in bits(nbs)]:
        print(label,E[h][:2],"L",L[h],"counts",count[h],"q",sum(count[h])-L[w])
print("failures",sum(not(nbs&pos) for w,x,z,nbs,pos,count,size,hidden in records))
```
