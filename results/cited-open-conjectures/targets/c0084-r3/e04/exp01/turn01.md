```python
import numpy as np
from collections import Counter

# Number group elements by BFS on the free E6 orbit of rho, in Dynkin labels.
adj = [(1,), (0,2), (1,3,5), (2,4), (3,), (2,)]
rho = (1,)*6
states, index = [rho], {rho:0}
length, parent, lead, rows = [0], [-1], [-1], []
for g,p in enumerate(states):
    row = []
    for i,nb in enumerate(adj):
        v = list(p)
        v[i] = -p[i]
        for j in nb:
            v[j] += p[i]
        v = tuple(v)
        h = index.get(v)
        if h is None:
            h = len(states)
            index[v] = h
            states.append(v)
            length.append(length[g]+1)
            parent.append(g)
            lead.append(i)
        row.append(h)
    rows.append(row)
N = len(states)
assert N == 51840
S = np.array(rows,dtype=np.int32).T.copy()
L = np.array(length,dtype=np.int16)
pa, le = np.array(parent), np.array(lead)
ranks = [np.flatnonzero(L==k) for k in range(37)]
def eword(g):
    out = []
    while g:
        out.append(lead[g])
        g = parent[g]
    return out
def digits(g):
    return ''.join(str(i+1) for i in eword(g)) or 'e'
def act(G,word,g=0):
    for i in reversed(word):
        g = G[i,g]
    return g

# Actual right actions and maximal lifts. Maximality is checked before, not
# substituted for, literal adjacency.
R = np.empty_like(S)
R[:,0] = S[:,0]
for ids in ranks[1:]:
    R[:,ids] = S[le[ids][None,:], R[:,pa[ids]]]
J = [0,2,4,5]
C = np.arange(N,dtype=np.int32)
for ids in reversed(ranks):
    for j in J:
        h = R[j,ids]
        asc = L[h] > L[ids]
        C[ids[asc]] = C[h[asc]]
assert len(set(C)) == 2160 and L[C[0]] == 5
P = np.stack((S[0,S[4]], S[1,S[3]], S[2], S[5]))
F, fw = [0], {0:()}
for g in F:
    for i,h in enumerate(P[:,g]):
        if h not in fw:
            fw[h] = (i,) + fw[g]
            F.append(h)
assert len(F)==1152
F = np.array(F,dtype=np.int32)
fi = np.full(N,-1,dtype=np.int32)
fi[F] = np.arange(len(F))
PF = fi[P[:,F]]
fmin = {}
for g in F:
    fmin.setdefault(C[g],g)
tops = list(fmin)
assert len(tops)==96 and all(g in fw for g in tops)
def folded(g):
    return ''.join('abcd'[i] for i in fw[fmin[g]]) or 'e'

def reflections(G):
    found, perms = {}, []
    for p in G:
        found[p[0]] = len(perms)
        perms.append(p)
    for p in perms:
        for s in G:
            h = s[p[s[0]]]
            if h not in found:
                found[h] = len(perms)
                perms.append(s[p[s]])
    return np.stack(perms), found
T, ti = reflections(S)
FT, fti = reflections(P)
assert (len(T),len(FT)) == (36,24)
sigma = [4,3,2,1,0,5]
factors = {}
for i,p in enumerate(T):
    j = ti[act(S,[sigma[k] for k in eword(p[0])])]
    if i < j:
        z = p[T[j,0]]
        if z in fti:
            assert T[j,p[0]]==z
            factors[fti[z]] = (i,j)
assert len(factors)==12 and all(FT[k,0] not in ti for k in factors)

def ideal(G,word):
    inside = np.zeros(G.shape[1],dtype=bool)
    inside[0] = True
    for i in reversed(word):
        inside |= inside[G[i]]
    return inside
E = {w:ideal(S,eword(w)) for w in tops}
# For propagation use *every* E6 vertex and all length-one reflection edges.
covers = []
for k,u in enumerate(ranks[:-1]):
    a,b = np.nonzero(L[T[:,u]] == k+1)
    covers.append((u[b],T[a,u[b]]))

seed = C[act(P,[2,0,1,2,0,1])]
base = C[0]
splitseed = P[1,base]
tops = [seed]+[w for w in tops if w!=seed]
print('word convention: folded words displayed below are minima, append w_J after expansion')
stats = Counter()
hists = {}
def tick(key,n):
    hists.setdefault(key,Counter())[int(n)] += 1
example = None
failure = None
records = []
for w in tops:
    I = E[w]
    IF = ideal(PF,fw[w])
    assert np.array_equal(IF,I[F])
    D = I[T].sum(axis=0,dtype=np.int16)
    q = D-L[w]
    assert q[w]==0 and q[I].min()==0
    fQ = IF[fi[FT[:,F]]].sum(axis=0,dtype=np.int16)-len(fw[w])
    H = I & (q>0)
    for u,v in reversed(covers):
        H[u[H[v]]] = True
    if w==seed:
        print('SEED maximal top, length, ideal size:',digits(w),int(L[w]),int(I.sum()))
        for name,g in [('bottom',base),('split',splitseed),('s2 bottom',S[1,base]),('s4 bottom',S[3,base])]:
            print('SEED',name,digits(g),'length,degree,defect,maximal,inside:',
                  int(L[g]),int(D[g]),int(q[g]),C[g]==g,bool(I[g]))
        print('SEED folded full defects:',int(fQ[fi[base]]),int(fQ[fi[splitseed]]))
        print('SEED all upward maximal neighbors (left label,degree):',
              [(digits(t[0]),int(D[t[base]])) for t in T if
               I[t[base]] and C[t[base]]==t[base] and L[t[base]]>L[base]])
    for x in tops:
        if not I[x]:
            continue
        stats['comparable'] += 1
        if q[x]!=0:
            continue
        stats['zero'] += 1
        if not H[x]:
            continue
        stats['need'] += 1
        ys = T[:,x]
        ok = I[ys] & (C[ys]==ys) & (L[ys]>L[x])
        det = ok & (q[ys]>0)
        n = int(det.sum())
        tick('all needing detection: positive literal maxima',n)
        tick('all needing detection: fixed positive literal maxima',np.count_nonzero(fi[ys[det]]>=0))
        if not n and failure is None:
            above = np.zeros(N,dtype=bool)
            above[x] = True
            for u,v in covers:
                above[v[above[u]]] = True
            z = np.flatnonzero(above & I & (q>0))[0]
            failure = dict(w=digits(w),x=digits(x),z=digits(z),Lw=int(L[w]),
                           degrees=[int(D[g]) for g in (x,z)],
                           all_maximal_up=[(digits(T[j,0]),digits(ys[j]),int(D[ys[j]]))
                                           for j in np.flatnonzero(ok)])
        classes = set()
        for k,ij in factors.items():
            raw = FT[k,x]
            z = C[raw]
            if z==x or not I[z] or not E[z][x] or q[z]<=0:
                continue
            assert len(fw[z])>len(fw[x])
            category = 'literal folded split' if raw==z else 'lifted quotient-only split'
            classes.add(category)
            stats[category+' incidences'] += 1
            inherited = fQ[fi[x]]==0 and fQ[fi[z]]>0
            if inherited:
                classes.add(category+' inherited')
                stats[category+' inherited incidences'] += 1
            if raw==z:
                assert z not in ys
                halves = sum(bool(det[j]) for j in ij)
                tick('literal split incidences: positive literal halves',halves)
                if example is None or (n,halves)<example[0]:
                    example = ((n,halves),dict(w=folded(w),x=folded(x),z=folded(z),
                               w_full=digits(w),x_full=digits(x),z_full=digits(z),
                               length=int(L[w]),degrees=[int(D[g]) for g in (x,z)],
                               folded_defects=[int(fQ[fi[g]]) for g in (x,z)],
                               factors=[digits(T[j,0]) for j in ij],
                               neighbors=[(digits(T[j,0]),int(D[ys[j]])) for j in np.flatnonzero(ok)]))
        for category in classes:
            tick(category+' endpoint pairs: positive literal maxima',n)
        if 'literal folded split' in classes:
            records.append((folded(w),folded(x),n))
print('COUNTS',dict(stats))
for key,h in sorted(hists.items()):
    print(key,sorted(h.items()))
print('LITERAL SPLIT RECORDS (top,bottom,detector count)',records)
print('MINIMUM SPLIT EXAMPLE',example)
print('COUNTEREXAMPLE',failure)
```
