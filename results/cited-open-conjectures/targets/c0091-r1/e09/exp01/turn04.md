```python
import itertools as I, collections as C, time
import numpy as np
import networkx as nx

t0=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E],np.int32)
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
act=D[:,tri]@np.array([144,12,1])
rep=np.unique(act.min(axis=0))
Q=tri[rep]
# Each entry is an actual labelled target state, not just its orbit.
GQ=D[:,Q].transpose(1,0,2)
bits=np.left_shift(np.uint32(1),np.arange(24,dtype=np.uint32))
pw=12**np.arange(4,-1,-1,dtype=np.int32)
choices=np.array(list(I.product(range(2),repeat=6)),bool)
def four(g,ports):
    n=len(g); N=[tuple(g[v]) for v in range(n)]
    triples=[set(a) for a in N if len(a)==3]
    o=[]; used=set(); before=[]; test=[]
    while len(o)<n:
        v=max(set(range(n))-used,key=lambda v:(
            sum(v in a and a-{v}<=used for a in triples),
            len(used.intersection(N[v])),sum(len(a&used) for a in triples if v in a),
            len(N[v]),-v))
        before.append(tuple(used.intersection(N[v])))
        used.add(v);o.append(v)
        test.append([tuple(a-{v}) for a in triples if v in a and a<=used])
    c=[-1]*n; ss=set()
    def dfs(i,k):
        if i==n:
            r=[]
            for v in ports:
                a,b=(c[j] for j in N[v])
                lo,hi=sorted((a,b) if a!=b else set(range(4))-{a,c[v]})
                r.append(12*E.index((c[v],lo))+E.index((c[v],hi)))
            ss.add(tuple(r));return
        v=o[i]
        for x in range(min(4,k+1)):
            if any(c[j]==x for j in before[i]):continue
            if any(len({c[a],c[b],x})!=2 for a,b in test[i]):continue
            c[v]=x;dfs(i+1,max(k,x+1))
        c[v]=-1
    dfs(0,0)
    tab=np.zeros(12**5,bool)
    ss=list(ss)
    for i in range(0,len(ss),256):
        s=np.array(ss[i:i+256],np.int32)
        d=np.where(choices[None,:,:],(s%12)[:,None,:],(s//12)[:,None,:])
        u=norm[d[:,:,0,None],d][:,:,1:]
        tab[u@pw]=1;tab[sw[u]@pw]=1
    t=tab.reshape((12,)*5)
    z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=t[np.ix_(p,p,p,p,p)]
    return z

h=nx.Graph([(0,1)])
for a,b,c in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:nx.add_path(h,[a,c,b])
nx.add_cycle(h,range(9,14))
spokes=[(v,v+5) for v in range(4,9)];h.add_edges_from(spokes)
s=nx.Graph()
for cy in [(0,1,2),(5,8,9),(3,6,4,7)]:nx.add_cycle(s,cy)
joins=[(0,3),(1,4),(2,5),(6,8),(7,9)];s.add_edges_from(joins)
perms=list(I.permutations(range(6)))
# Flatten the six indices into the original table's port order before lookup.
fields=[rev[Q[:,None,k]] for k in range(3)]+[GQ[:,:,k] for k in range(3)]
index=np.array([sum(int(12**(5-ax))*fields[i] for i,ax in enumerate(p)) for p in perms],np.int32)
aligned=np.array([all((p[k]+3)%6==p[k+3] for k in range(3)) for p in perms])
words=[]; meta=[]
for name,parent,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        g=parent.copy();g.remove_edges_from(cut)
        if not nx.is_connected(g):continue
        z=four(g,tuple(e[0] for e in cut)+tuple(e[1] for e in cut)).ravel()
        words.append(z[index]@bits)
        meta.append((name,cut))
A=np.array(words)
group=np.array([[P.index(tuple(p[k] for k in q)) for q in P] for p in P])
def compose(x,y):
    v=0
    while x:
        a=x&-x;x-=a
        j=a.bit_length()-1
        z=y
        while z:
            b=z&-z;z-=b
            v|=1<<int(group[j,b.bit_length()-1])
    return v
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any(x&y==y for y in ans):ans.append(x)
    return ans
for name,arrays in [('aligned',A[:,aligned]),('all orders',A)]:
    mats=arrays.reshape(-1,len(rep))
    z=np.count_nonzero(mats,axis=0)
    print(name,len(mats),"available single-orbit counts per tile min/max",
          np.count_nonzero(mats,axis=1).min(),np.count_nonzero(mats,axis=1).max())
    rank=sorted(range(len(Q)),key=lambda j:-z[j])
    print("best common orbit supports",[(j,int(z[j])) for j in rank[:12]])
    common=[j for j in rank if z[j]==len(mats)]
    print("common orbit indices",common)
    for j in common[:8]:
        letters=minimal(map(int,mats[:,j]))
        levels=[];prev=letters;seen=set()
        for n in range(1,9):
            levels.append((n,len(prev),sum(x%2==0 for x in prev),min(x.bit_count() for x in prev)))
            sig=tuple(prev)
            if sig in seen or len(prev)*len(letters)>100000:break
            seen.add(sig)
            prev=minimal(compose(a,b) for a in prev for b in letters)
        print("orbit",j,tuple(E[k] for k in Q[j]),"minimal products: length,count,nonclosing,min size",levels)
print("parent cuts",meta)
print("elapsed",round(time.monotonic()-t0,2))
```
