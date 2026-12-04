```python
import os, glob, itertools, tempfile
import numpy as np

work = tempfile.mkdtemp(prefix="mask_local_")
print("directory", work, flush=True)
def partitions(n, ends):
    a = np.array([[0,1]], dtype=np.uint8)
    for k in range(2, 2*n):
        bound = a.max(1)+1
        parts = []
        for v in range(k+1):
            b = bound >= v
            if k%2:
                b &= a[:,-1] != v
            if k in ends:
                b &= (a[:,-1]!=a[:,-3]) | (v!=a[:,-2])
            p = a[b]
            if len(p):
                parts.append(np.column_stack((p,np.full(len(p),v,np.uint8))))
        a = np.concatenate(parts)
    return a
def rel(a,b,c,d):
    ac,ad,bc,bd=a==c,a==d,b==c,b==d
    return np.select([ac&bd,ad&bc,ac,ad,bc,bd],[5,6,1,2,3,4],0)
def bit(a,i,j):
    return np.left_shift(np.uint32(1),rel(*a[:,2*i:2*i+2].T,*a[:,2*j:2*j+2].T).astype(np.uint32))
T=np.array([(m&~12)|((m&4)<<1)|((m&8)>>1) for m in range(128)])
X,Y,Z=np.ogrid[:128,:128,:128]
M=np.arange(128)
def unpack(tab):
    buf=b"".join(x.to_bytes(16,"little") for row in tab for x in row)
    return np.unpackbits(np.frombuffer(buf,np.uint8),bitorder="little").reshape(128,128,128).astype(bool)

# Recover the prior table, or recompute if this runner has a fresh /tmp.
prev=glob.glob("/tmp/four_clique_masks_*/tri12.npy")
if prev:
    tri=np.unpackbits(np.load(prev[-1])).reshape(128,128,128).astype(bool)
else:
    a=partitions(6,{3,7,11})
    def link(i,j):
        p=bit(a,i+1,j); n=bit(a,i,j)|bit(a,i,j+1)|bit(a,i+1,j+1)
        return 128*p+n,(p&n)==0
    u,g=link(0,2); v,h=link(2,4)
    w=bit(a,0,4)|bit(a,0,5)|bit(a,1,4)|bit(a,1,5)
    keys=np.unique(((u.astype(np.uint64)<<21)|(v.astype(np.uint64)<<7)|w)[g&h])
    avoid=[sum(1<<int(m) for m in M[(M&n)==0]) for n in range(128)]
    by={}
    for q in keys.tolist():
        ab,bc,ac=q>>21,(q>>7)&16383,q&127
        d=by.setdefault(ab,{}); d[bc]=d.get(bc,0)|avoid[ac]
    def matching(k):
        p,n=divmod(k,128)
        return M[((M&p)!=0)&((M&n)==0)]
    tab=[[0]*128 for _ in M]
    for ab,d in by.items():
        mid=[0]*128
        for bc,s in d.items():
            for j in matching(bc): mid[j]|=s
        for i in matching(ab): tab[i]=[x|y for x,y in zip(tab[i],mid)]
    path=unpack(tab)
    tri=~(path[X,Z,Y]|path[T[X],Y,Z]|path[Y,T[Z],X])
    del a,keys
mixed=(X>0)&(Y>0)&(Z>0)&(X<127)&(Y<127)&(Z<127)
assert (tri & mixed).sum()==289881

# A stationary cop in class A must leave a chordless C4 in B union C:
# otherwise station a second cop in D, and one mobile cop wins in the
# remaining chordal component. The C4 uses a 2-by-2 cross matching.
a=partitions(5,{5,9})  # A, B0,B1, C0,C1
ab=bit(a,0,1)|bit(a,0,2); ac=bit(a,0,3)|bit(a,0,4)
p=bit(a,1,3)|bit(a,2,4); n=bit(a,1,4)|bit(a,2,3)
g=(p&n)==0
keys=np.unique(((ab<<21)|(ac<<14)|(p<<7)|n)[g])
tab=[[0]*128 for _ in M]
zsets={}
for q in keys.tolist():
    f,h,p,n=q>>21,(q>>14)&127,(q>>7)&127,q&127
    if (p,n) not in zsets:
        zsets[p,n]=sum(1<<int(m) for m in M[((M&p)==p)&((M&n)==0)])
    tab[127^f][127^h] |= zsets[p,n]
for b in (1,2,4,8,16,32,64):
    for i in range(128):
        if not i&b: tab[i]=[x|y for x,y in zip(tab[i],tab[i|b])]
    for row in tab:
        for i in range(128):
            if not i&b: row[i]|=row[i|b]
c4=unpack(tab)
tri &= mixed & c4 & c4[T[X],Z,Y] & c4[T[Y],T[Z],X]
print("triangle types after requiring a private C4 opposite each vertex:",
      int(tri.sum()), [int(tri[((X&1)+(Y&1)+(Z&1))==k].sum()) for k in range(4)],flush=True)

# For each orbit of three initial cops (three distinct classes), require a
# non-neighbor in the fourth class. Star masks point from cop to target.
star=np.ones((128,128,128),bool)
for s in partitions(3,set()):
    pairs=list(zip(s[::2],s[1::2]))
    t=int(max(s))+3
    r,s2=np.array(list(itertools.permutations(range(t),2))).T
    triples=np.unique(np.array([rel(a,b,r,s2) for a,b in pairs]).T,axis=0)
    table=np.zeros((128,128,128),bool)
    for i,j,k in triples:
        table[127^(1<<int(i)),127^(1<<int(j)),127^(1<<int(k))]=1
    for axis in range(3):
        q=np.moveaxis(table,axis,0)
        for b in (1,2,4,8,16,32,64):
            v=q.reshape((128//(2*b),2,b,128,128))
            v[:,0] |= v[:,1]
    star &= table
star &= mixed
print("non-dominating mixed star types:",int(star.sum()),flush=True)
np.save(os.path.join(work,"tri.npy"),np.packbits(tri.ravel()))
np.save(os.path.join(work,"star.npy"),np.packbits(star.ravel()))

# Compile each ternary relation into an ordered binary decision diagram.
# Root true implies membership: only downward implications are needed.
from pysat.solvers import Solver
solver=Solver(name="g4")
edges=list(itertools.combinations(range(4),2))
eq=lambda i,j:edges.index(tuple(sorted((i,j))))
top=42
def impose(table,indices):
    global top
    ids=table.ravel().astype(np.int32)   # 0=false, 1=true, internal IDs offset by 1
    for var in reversed([7*e+b+1 for e in indices for b in range(6,-1,-1)]):
        a,b=ids[::2],ids[1::2]
        same=a==b
        vals,inv=np.unique((a[~same].astype(np.int64)<<32)|b[~same],return_inverse=True)
        nodes=np.arange(top+2,top+2+len(vals),dtype=np.int32)
        top+=len(vals)
        for node,q in zip(nodes.tolist(),vals.tolist()):
            for child,guard in [(q>>32,var),(q&0xffffffff,-var)]:
                if child!=1:
                    cl=[-(node-1),guard]
                    if child: cl.append(child-1)
                    solver.add_clause(cl)
        ids=a.copy(); ids[~same]=nodes[inv]
    root=int(ids[0]); assert root>1
    solver.add_clause([root-1])
for a,b,c in itertools.combinations(range(4),3):
    impose(tri,[eq(a,b),eq(a,c),eq(b,c)])
for target in range(4):
    others=[i for i in range(4) if i!=target]
    ii=[M if i<target else T for i in others]
    impose(star[np.ix_(*ii)],[eq(i,target) for i in others])
print("SAT variables",top,"clauses",solver.nof_clauses(),flush=True)
for j in range(12):
    if not solver.solve():
        print("UNSAT after",j,"models",flush=True); break
    model=set(solver.get_model())
    m=[sum(1<<b for b in range(7) if 7*e+b+1 in model) for e in range(6)]
    print("survivor of necessary filters",m,flush=True)
    solver.add_clause([(-v if v in model else v) for v in range(1,43)])
```

