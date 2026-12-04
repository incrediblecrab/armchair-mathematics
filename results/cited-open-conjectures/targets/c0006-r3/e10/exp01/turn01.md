```python
import os, sys, tempfile, subprocess, shutil, time
from pathlib import Path

root = Path(tempfile.mkdtemp(prefix="mc3_two_repairs_"))
cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
print("Work directory:", root, "compiler:", cc, flush=True)

csrc = r"""
#include <stdint.h>
/* Vertices in ord are in increasing order; adjacency is 1 for blue. */
int ap(int n, int stride, const uint8_t *ord, const uint8_t *adj,
       int target, uint8_t *witness) {
    uint8_t L[82][82], R[82][82];
    int best=1;
    for (int i=n-1;i>=0;--i) {
        L[i][i]=R[i][i]=1;
        for (int j=i+1;j<n;++j) {
            int l=L[i][j-1], r=R[i+1][j];
            if (adj[stride*ord[i]+ord[j]]) {
                int a=1+r, b=1+l;
                L[i][j]=l>a?l:a; R[i][j]=r>b?r:b;
            } else {
                L[i][j]=l; R[i][j]=r;
            }
            if (L[i][j]>best) best=L[i][j];
            if (L[i][j]>=target) {
                int a=i,b=j,left=1;
                for (int k=0;k<target;++k) {
                    int need=target-k;
                    if (need>1) {
                        if (left) while (L[a][b-1]>=need) --b;
                        else while (R[a+1][b]>=need) ++a;
                    }
                    witness[k]=left?ord[a++]:ord[b--];
                    left=!left;
                }
                return target;
            }
        }
    }
    return best;
}
"""
if cc:
    (root/"ap.c").write_text(csrc)
    subprocess.run([cc, "-O3", "-std=c99", "-shared", "-fPIC",
                    str(root/"ap.c"), "-o", str(root/"ap.so")], check=True)

src = r'''
import ctypes as ct
import itertools as it
import sys, time
from pathlib import Path
from collections import Counter
from pysat.solvers import Minisat22

root = Path(__file__).parent
native = (root/"ap.so").exists()
if native:
    ap = ct.CDLL(str(root/"ap.so")).ap
    ap.argtypes = [ct.c_int, ct.c_int, ct.c_char_p, ct.c_void_p, ct.c_int, ct.c_void_p]
    ap.restype = ct.c_int

bluepairs = {"AB","AC","BE","CD","DE"}
def blue(a,b):
    return a==b or "".join(sorted((a,b))) in bluepairs

class Graph:
    def __init__(self,w):
        self.w=w
        self.m=m=len(w)
        self.s=s=m+2
        self.ids=bytes(range(m))
        self.A=bytearray(s*s)
        for i,j in it.combinations(range(m),2):
            self.edge(i,j,blue(w[i],w[j]))
        self.buf=(ct.c_ubyte*(s*s)).from_buffer(self.A)
        self.out=(ct.c_ubyte*s)()
    def edge(self,i,j,b):
        self.A[i*self.s+j]=self.A[j*self.s+i]=b
    def vertex(self,i,red):
        for j in range(self.m):
            self.edge(i,j,j not in red)
    def score(self,order,h):
        if native:
            z=ap(len(order),self.s,order,self.buf,h,self.out)
            return z, list(self.out[:h]) if z==h else None
        n=len(order)
        L=[[1]*n for _ in order]; R=[[1]*n for _ in order]
        best=1
        for i in reversed(range(n)):
            for j in range(i+1,n):
                l,r=L[i][j-1],R[i+1][j]
                if self.A[order[i]*self.s+order[j]]:
                    L[i][j],R[i][j]=max(l,1+r),max(r,1+l)
                else:
                    L[i][j],R[i][j]=l,r
                best=max(best,L[i][j])
                if L[i][j]>=h:
                    a,b=i,j; p=[]
                    for k in range(h):
                        need=h-k
                        if k%2==0:
                            while need>1 and L[a][b-1]>=need: b-=1
                            p.append(order[a]); a+=1
                        else:
                            while need>1 and R[a+1][b]>=need: a+=1
                            p.append(order[b]); b-=1
                    return h,p
        return best,None

def bounds(p,m,g):
    v=[i for i in p if i<m]
    return (max((i+1 for i in v if i<g),default=0),
            min((i for i in v if i>=g),default=m))

def neg_interval(base,m,lo,hi):
    # Variable base+i+1 means "gap <= i", where gaps count preceding core vertices.
    return ([base+lo] if lo else [])+([-base-hi-1] if hi<m else [])

def gap_clauses(base,m,allowed):
    clauses=[[-(base+i),base+i+1] for i in range(1,m)]
    for valid,group in it.groupby(range(m+1),key=allowed.__contains__):
        run=list(group)
        if not valid:
            clauses.append(neg_interval(base,m,run[0],run[-1]))
    return clauses

def certify(G,order,t):
    n=len(order)
    def red(i,j): return not G.A[order[i]*G.s+order[j]]
    rededges=[(i+1,j+1) for i,j in it.combinations(range(n),2) if red(i,j)]
    triangles=[(i+1,j+1,k+1) for i,j,k in it.combinations(range(n),3)
               if red(i,j) and red(i,k) and red(j,k)]
    L=[[1]*n for _ in order]; R=[[1]*n for _ in order]
    for width in range(1,n):
        for i in range(n-width):
            j=i+width
            a,b=L[i][j-1],R[i+1][j]
            L[i][j],R[i][j]=(a,b) if red(i,j) else (max(a,1+b),max(b,1+a))
    col=[row[-1] for row in L]
    assert n==5*t and not triangles and max(col)<=2*t
    print("CERTIFIED",dict(k=3,ell=2*t+1,N=n,red_edges=rededges,
                           red_triangles=triangles,L_last_column=col),flush=True)

def repair(G,t,deleted,st):
    m=G.m; x=m; y=m+1; h=2*t+1
    core=G.ids; xb=bytes([x]); yb=bytes([y])
    sx=[core[:g]+xb+core[g:] for g in range(m+1)]
    sy=[core[:g]+yb+core[g:] for g in range(m+1)]
    supp={a:{i for i,b in enumerate(G.w) if not blue(a,b)} for a in "ABCDE"}
    placements={}
    for a in "ABCDE":
        if any(a in pair and all(d not in pair for d in deleted) for pair in bluepairs):
            continue  # full 2t-clique blue to the exception
        G.vertex(x,supp[a])
        good=set(); g=0
        while g<=m:
            _,p=G.score(sx[g],h)
            if p is None:
                good.add(g); g+=1
            else:
                assert x in p
                g=bounds(p,m,g)[1]+1
        if good: placements[a]=good
    if not placements: return False
    st["has_slot"]+=1
    for a,b in it.product(placements,repeat=2):
        gx,gy=placements[a],placements[b]
        if min(gx)>max(gy): continue
        U,V=supp[a],supp[b]
        overlap=sorted(U&V)
        # Disjoint supports: recolouring xy red can only help.
        # With xy blue, saturation gives a C5 word (unless xy can be made red);
        # at 5t its letter counts must all be t by summing the five clique bounds.
        modes=[True]
        if overlap and sorted((a,b))==sorted(deleted): modes.append(False)
        for xyred in modes:
            st["sat_instances"]+=1
            var={v:2*m+i+1 for i,v in enumerate(overlap)} if xyred else {}
            clauses=gap_clauses(0,m,gx)+gap_clauses(m,m,gy)
            clauses.extend([[-(m+i+1),i+1] for i in range(m)])  # x <= y as gaps
            G.edge(x,y,not xyred)
            with Minisat22(bootstrap_with=clauses) as S:
                if var:
                    # Declare all partition bits, including those still unconstrained.
                    z=max(var.values())
                    S.add_clause([z,-z])
                while S.solve():
                    st["models"]+=1
                    pos={v for v in S.get_model() if v>0}
                    g=next((i for i in range(m) if i+1 in pos),m)
                    j=next((i for i in range(m) if m+i+1 in pos),m)
                    assert g in gx and j in gy and g<=j
                    order=core[:g]+xb+core[g:j]+yb+core[j:]
                    G.vertex(x,U); G.vertex(y,V)
                    # A copy even in this relaxation blocks the gaps for every partition.
                    _,p=G.score(order,h)
                    relaxed=p is not None
                    if p is None and var:
                        for v,z in var.items():
                            G.edge(x,v,z not in pos); G.edge(y,v,z in pos)
                        for seq in (sx[g],sy[j],order):
                            _,p=G.score(seq,h)
                            if p is not None: break
                    if p is None:
                        certify(G,order,t)
                        print("core",G.w,"deleted types",deleted,"gaps",g,j,
                              "support representatives",a,b,"xy red",xyred,flush=True)
                        return True
                    # Check the learned obstruction directly in the ordered colouring.
                    ordered=sorted(p,key=order.index)
                    assert p==[ordered[k//2] if k%2==0 else ordered[-1-k//2]
                               for k in range(h)]
                    assert all(G.A[u*G.s+v] for u,v in zip(p,p[1:]))
                    C=[]
                    if x in p: C.extend(neg_interval(0,m,*bounds(p,m,g)))
                    if y in p: C.extend(neg_interval(m,m,*bounds(p,m,j)))
                    if not relaxed:
                        for u,v in zip(p,p[1:]):
                            if u<v: u,v=v,u
                            if v in var and u in (x,y):
                                C.append(var[v] if u==x else -var[v])
                    assert all((abs(z) in pos)!=(z>0) for z in C)
                    S.add_clause(C)
    return False

def run(first,last,skip,limit):
    start=time.monotonic()
    for t in range(first,last+1):
        W="AB"*t+"E"*t+"DC"*t
        words=Counter()
        for i,j in it.combinations(range(len(W)),2):
            words[W[:i]+W[i+1:j]+W[j+1:]]+=1
        st=Counter(); viable=[]
        for w,mult in words.items():
            G=Graph(w)
            if G.score(G.ids,2*t+1)[1] is None:
                viable.append((w,mult))
        print("CORE",t,"raw",sum(words.values()),"distinct",len(words),
              "viable raw",sum(n for _,n in viable),"viable distinct",len(viable),flush=True)
        for idx,(w,mult) in enumerate(viable):
            if t==first and idx<skip: continue
            if time.monotonic()-start>limit:
                print("RESUME",t,idx,"partial segment stats",dict(st),flush=True)
                return
            G=Graph(w)
            deleted=list((Counter(W)-Counter(w)).elements())
            if repair(G,t,deleted,st): return
        print("EXCLUDED",t,"from viable index",skip if t==first else 0,
              dict(st),"elapsed",round(time.monotonic()-start,1),flush=True)
if __name__=="__main__":
    run(*map(int,sys.argv[1:]))
'''
(root/"search.py").write_text(src)
subprocess.run([sys.executable,"-u",str(root/"search.py"),"4","16","0","245"],check=True)
```
