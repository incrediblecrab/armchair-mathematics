```python
import itertools as I, collections as C, time
import numpy as np
import networkx as nx

t0=time.monotonic()
E=list(I.permutations(range(4),2)); P=list(I.permutations(range(4)))
D=np.array([[E.index((p[a],p[b])) for a,b in E] for p in P],np.int32)
rev=np.array([E.index((b,a)) for a,b in E])
norm=np.array([next(d for d in D if d[i]==0) for i in range(12)])
sw=D[P.index((0,1,3,2))]
tri=np.array(list(I.product(range(12),repeat=3)),np.int32)
wt=np.array([144,12,1])
act=D[:,tri]@wt
rep=np.unique(act.min(axis=0)); n=len(rep)
orb=np.searchsorted(rep,act.min(axis=0))
target=act[:,rep].T
flip=rev[tri]@wt
ow=np.array([orb[tri[rep][:,p]@wt] for p in I.permutations(range(3))])
oflip=orb[flip[rep]]
choice=np.array(list(I.product(range(2),repeat=6)),bool)
pw=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g,ports):
    N=[tuple(g[v]) for v in range(len(g))]
    triples=[set(a) for a in N if len(a)==3]
    o=[]; used=set(); before=[]; test=[]
    while len(o)<len(g):
        v=max(set(g)-used,key=lambda v:(
            sum(v in a and a-{v}<=used for a in triples),
            len(used.intersection(N[v])),sum(len(a&used) for a in triples if v in a),
            len(N[v]),-v))
        before.append(tuple(used.intersection(N[v])))
        used.add(v);o.append(v)
        test.append([tuple(a-{v}) for a in triples if v in a and a<=used])
    c=[-1]*len(g); sig=set()
    def dfs(i,k):
        if i==len(g):
            row=[]
            for v in ports:
                a,b=(c[j] for j in N[v])
                lo,hi=sorted((a,b) if a!=b else set(range(4))-{a,c[v]})
                row.append(12*E.index((c[v],lo))+E.index((c[v],hi)))
            sig.add(tuple(row));return
        v=o[i]
        for x in range(min(4,k+1)):
            if any(c[j]==x for j in before[i]):continue
            if any(len({c[a],c[b],x})!=2 for a,b in test[i]):continue
            c[v]=x;dfs(i+1,max(k,x+1))
        c[v]=-1
    dfs(0,0)
    tab=np.zeros(12**5,bool); ss=list(sig)
    for i in range(0,len(ss),256):
        s=np.array(ss[i:i+256],np.int32)
        d=np.where(choice[None,:,:],(s%12)[:,None,:],(s//12)[:,None,:])
        u=norm[d[:,:,0,None],d][:,:,1:]
        tab[u@pw]=1;tab[sw[u]@pw]=1
    tab=tab.reshape((12,)*5)
    z=np.empty((12,)*6,bool)
    for i,p in enumerate(norm):z[i]=tab[np.ix_(p,p,p,p,p)]
    return z

h=nx.Graph([(0,1)])
for a,b,c in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:nx.add_path(h,[a,c,b])
nx.add_cycle(h,range(9,14))
spokes=[(v,v+5) for v in range(4,9)];h.add_edges_from(spokes)
s=nx.Graph()
for cy in [(0,1,2),(5,8,9),(3,6,4,7)]:nx.add_cycle(s,cy)
joins=[(0,3),(1,4),(2,5),(6,8),(7,9)];s.add_edges_from(joins)
def integer(x):return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def minima(xs):
    ans=[]
    for x in sorted(set(xs),key=int.bit_count):
        if not any(x&y==y for y in ans):ans.append(x)
    return ans
def matrix(k):
    return np.unpackbits(np.frombuffer(k.to_bytes((n*n+7)//8,"little"),np.uint8),
                         bitorder="little")[:n*n].reshape(n,n)
def images(m):
    return [integer(m[np.ix_(a,b)]) for a in ow for b in ow]
profiles={}; B=set(); singles=C.Counter(); failgraphs={}; cuts=0
for name,g,matching in [('H',h,spokes),('TS',s,joins)]:
    for cut in I.combinations(matching,3):
        q=g.copy();q.remove_edges_from(cut)
        if not nx.is_connected(q):continue
        cuts+=1
        ports=tuple(a for a,b in cut)+tuple(b for a,b in cut)
        z=four(q,ports)
        for l in I.combinations(range(6),3):
            r=tuple(a for a in range(6) if a not in l)
            A=z.transpose(l+r).reshape(1728,1728)[flip[rep]]
            T=A[:,target].sum(axis=2,dtype=np.uint8)
            assert T.shape==(74,74)
            k=T.tobytes()
            if k not in profiles:
                profiles[k]=T
                B.update(images(T>0))
            for p in I.permutations(range(3)):
                # Quotient simultaneous wire relabellings for singleton closures.
                gg=q.copy()
                es=[(ports[l[j]],ports[r[p[j]]]) for j in range(3)]
                if any(gg.has_edge(a,b) for a,b in es):
                    singles['invalid']+=1;continue
                gg.add_edges_from(es)
                jarr=tri[rep][:,np.argsort(p)]@wt
                if A[np.arange(n),jarr].any():singles['four']+=1;continue
                singles['no four']+=1
                u=nx.weisfeiler_lehman_graph_hash(gg,iterations=4)
                bucket=failgraphs.setdefault(u,[])
                if not any(nx.is_isomorphic(gg,b) for b in bucket):bucket.append(gg)
print("parent cuts",cuts,"arbitrary ordered generators",720*cuts,
      "orbit-count profiles (before wire action)",len(profiles),
      "singleton census modulo simultaneous wire order",dict(singles),flush=True)

def branch(g):
    N={v:tuple(sorted(g[v])) for v in g}; levels=[0]*(len(g)+1)
    def visit(c,ne,vs):
        levels[len(g)-len(vs)]+=1
        if not vs:return c
        best=None
        for v in sorted(vs):
            a=N[v];opts=[]
            for i in range(3):
                x,y=sorted((c[a[(i+1)%3]],c[a[(i+2)%3]]));z=c[a[i]]
                if z not in (x,y) and (x,y) not in ne:opts.append((x,y,z))
            if best is None or len(opts)<len(best[1]):best=v,opts
            if not opts:break
        v,opts=best
        for x,y,z in opts:
            f=lambda a:x if a==y else a
            ed={tuple(sorted((f(a),f(b)))) for a,b in ne}|{tuple(sorted((x,z)))}
            w=visit(tuple(map(f,c)),ed,vs-{v})
            if w is not None:return w
        return None
    return visit(tuple(range(len(g))),{tuple(sorted(e)) for e in g.edges()},set(g)),levels
for bucket in failgraphs.values():
    for g in bucket:
        witness,levels=branch(g)
        print("singleton obstruction",len(g),"unrestricted",witness,"search nodes",sum(levels),
              "graph6",nx.to_graph6_bytes(g,header=False).strip().decode(),flush=True)
        if witness is not None:
            print("EDGES",sorted(tuple(sorted(e)) for e in g.edges()),"colouring",witness,flush=True)

bmin=minima(B); bs=set(bmin)
canonical=[]
while bs:
    k=next(iter(bs));o=images(matrix(k));canonical.append(min(o));bs.difference_update(o)
print("nonempty orbit relations",len(B),"letter minima",len(bmin),
      "modulo independent left/right wire permutations",len(canonical),flush=True)

# Exact fixed point for the orbit projections, quotienting only by permutations
# that preserve the alphabet. In X*Y the middle wire permutation remains free.
# The separate labelled calculation will still be needed to close the palette.
alphabet=[matrix(k) for k in canonical]
right=[a[p] for a in alphabet for p in ow]
live={k:matrix(k) for k in canonical}
allmin=list(bmin); queue=C.deque(sorted(canonical)); count=0; ins=0
while queue and time.monotonic()-t0<160:
    k=queue.popleft()
    if k not in live:continue
    u=live[k]
    for v in right:
        w=(u@v)>0; j=integer(w);count+=1
        if any(j&y==y for y in allmin):continue
        imgs=set(images(w)); key=min(imgs)
        allmin=[y for y in allmin if not any(y&x==x for x in imgs)]+list(imgs)
        for old in list(live):
            if any(old&x==x for x in imgs):del live[old]
        live[key]=matrix(key);queue.append(key);ins+=1
print("orbit fixed point complete",not queue,"minimal products",len(allmin),
      "up to wiring",len(live),"extensions",count,"insertions",ins,flush=True)

# Test a cheaper sufficient mixing condition. For a selected left orbit a,
# retain the middle orbits b supporting >12 of the 24 palette permutations.
# Two such majority sets meeting at b guarantee ALL labelled boundary pairs.
Ts=list(profiles.values())
for how in ["total","majorities"]:
    score=lambda T: (T@np.bincount(orb)) if how=="total" else (T>12).sum(axis=1)
    for top in [1,2,3,4,6,8,12,16,24,32,48,74]:
        core=set()
        for T in Ts:
            v=score(T); mask=(v>=np.sort(v)[-top])&(v>0)
            core.update(integer(mask[p]) for p in ow)
        cm=minima(core)
        fc=[integer(np.unpackbits(np.frombuffer(c.to_bytes(10,"little"),np.uint8),
                                  bitorder="little")[oflip]) for c in cm]
        if all(x&y for x in cm for y in fc):break
    else:
        print("no universally compatible core",how,flush=True);continue
    thick=set()
    for T in Ts:
        v=score(T); mask=(v>=np.sort(v)[-top])&(v>0)
        for row in T[mask]>12:
            thick.update(integer(row[p]) for p in ow)
    tm=minima(thick)
    fm=[integer(np.unpackbits(np.frombuffer(c.to_bytes(10,"little"),np.uint8),
                              bitorder="little")[oflip]) for c in tm]
    print("compatible seam cores",how,"rank cutoff",top,"minimal core masks",len(cm),
          "minimal thick-output masks",len(tm),"disjoint thick-mask pairs",
          sum(not(x&y) for x in tm for y in fm),flush=True)
print("elapsed",round(time.monotonic()-t0,2))
```
