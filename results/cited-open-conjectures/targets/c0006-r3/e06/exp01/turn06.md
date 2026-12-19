```python
from itertools import combinations
from functools import lru_cache
import ctypes, hashlib, shutil, subprocess, tempfile, time, threading
from pathlib import Path
from pysat.solvers import Glucose4, Minisat22

# Project each tight pivot onto its 14 red neighbours, first alone and
# then with one blue neighbour. Propagate the ORIGINAL forbidden-copy
# clauses to closure on each projection. Keep both orientations of a
# blue pivot edge: at least one of its two arcs is red-detour-free.
cpp = r'''
#include <algorithm>
#include <array>
#include <vector>
using namespace std;
struct Clause { int col, len, e[7]; };
static vector<Clause> db[17];
static int id(int a,int b) { return 16*min(a,b)+max(a,b); }
static void init(int n) {
  if(!db[n].empty()) return;
  for(int m=0;m<(1<<n);m++) {
    int t=__builtin_popcount((unsigned)m);
    if(t!=4 && t!=8) continue;
    int a[8],s=0;
    for(int i=0;i<n;i++) if(m>>i&1) a[s++]=i;
    Clause c{};
    if(t==4) {
      c.col=1;c.len=4;
      for(int i=0;i<4;i++) c.e[i]=id(a[i],a[(i+1)%4]);
    } else {
      int p[]={0,7,1,6,2,5,3,4};
      c.col=2;c.len=7;
      for(int i=0;i<7;i++) c.e[i]=id(a[p[i]],a[p[i+1]]);
    }
    db[n].push_back(c);
  }
}
// 0=unknown, 1=red, 2=blue. Labels 0..13 are the red neighbours
// clockwise after v=14, and z=15 is the optional blue neighbour.
extern "C" int closeword(int w,int c,int k,int right,int mode,int *out) {
  const int n=k<0?15:16;
  init(n);
  vector<int> left,rt;
  for(int a=0;a<=14;a++) {
    if(a==k) (right?rt:left).push_back(15);
    if(a<14) (a<c?rt:left).push_back(a);
  }
  vector<int> order=left;
  order.push_back(14);
  order.insert(order.end(),rt.begin(),rt.end());
  int p[16]={};
  for(int i=0;i<n;i++) p[order[i]]=i;
  unsigned char C[256]={};
  auto cell=[&](int a,int b)->unsigned char& {return C[id(p[a],p[b])];};
  for(int a=0;a<14;a++) {
    cell(14,a)=1;
    for(int b=a+1;b<14;b++)
      if(!((w>>a&1) && !(w>>b&1))) cell(a,b)=2;
    if(k>=0 && ((!mode && a<k)||(mode && a>=k))) cell(15,a)=2;
  }
  if(k>=0) cell(14,15)=2;
  bool changed;
  do {
    changed=false;
    for(auto &cl:db[n]) {
      int unknown=-1,i;
      for(i=0;i<cl.len;i++) {
        int e=cl.e[i];
        if(C[e]==cl.col) continue;
        if(C[e] || unknown!=-1) break;
        unknown=e;
      }
      if(i!=cl.len) continue;
      if(unknown==-1) return 0;
      C[unknown]=3-cl.col;changed=true;
    }
  } while(changed);
  if(out) for(int a=0;a<n;a++) for(int b=a+1;b<n;b++)
    out[id(a,b)]=cell(a,b);
  return 1;
}
'''
def projections(lib):
    close=lib.closeword
    close.argtypes=[ctypes.c_int]*5+[ctypes.POINTER(ctypes.c_int)]
    out=(ctypes.c_int*256)()
    # Cheap independent path test before running clause closure.
    def viable(w,c):
        ids=list(range(c,14))+list(range(c))
        L=R=[1]*14
        for d in range(1,14):
            LL=[]; RR=[]
            for j in range(14-d):
                a,b=sorted((ids[j],ids[j+d]))
                blue=not(w>>a&1 and not(w>>b&1))
                LL.append(max(L[j],(1+R[j+1]) if blue else 0))
                RR.append(max(R[j+1],(1+L[j]) if blue else 0))
            if max(LL)>=8: return False
            L,R=LL,RR
        return True
    tab=[]
    baseline=extensions=refuted=extra_red=0
    for inds in combinations(range(14),7):
        w=sum(1<<j for j in inds)
        # Prefix of incoming vertices plus suffix of outgoing vertices
        # is a clique, so its size cannot exceed seven.
        if any(2*(w% (1<<j)).bit_count()<j for j in range(1,15)): continue
        for c in range(15):
            if not viable(w,c): continue
            baseline+=1
            if not close(w,c,-1,0,0,out): continue
            sk={(a,b):out[16*a+b] for a,b in combinations(range(14),2)}
            extra_red+=sum(x==1 for x in sk.values())
            ext={}
            for k in range(15):
                for right in (0,1):
                    if (right and k>c) or (not right and k<c): continue
                    for mode in (0,1):
                        extensions+=1
                        if close(w,c,k,right,mode,out):
                            ext[k,right,mode]=tuple(out[16*a+15] for a in range(14))
                        else: refuted+=1
            tab.append((w,c,sk,ext))
    print("tight cut-marked words: direct",baseline,"after copy-clause closure",len(tab),
          "forced red slot pairs summed",extra_red,
          "one-blue-neighbour placements refuted",refuted,"of",extensions,flush=True)
    return tab

N=25
V=range(N)
pairs=list(combinations(V,2))
def key(a,b): return (a,b) if a<b else (b,a)

class Formula:
    def __init__(self):
        self.nv=1; self.C=[[1]]; self.cache={}
        self.B={e:self.new() for e in pairs}
        self.lines={}
        for op in "TRLB":
            g={}
            for e in sorted(pairs,reverse=op in "RB"):
                g.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
            self.lines[op]=list(g.values())
    def new(self):
        self.nv+=1
        return self.nv
    def c(self,*l):
        if 1 not in l: self.C.append([x for x in l if x!=-1])
    def AND(self,a,b):
        if a==-1 or b==-1 or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        t=(a,b) if a<b else (b,a)
        if t not in self.cache:
            z=self.cache[t]=self.new()
            self.C.extend(([-z,a],[-z,b],[z,-a,-b]))
        return self.cache[t]
    def OR(self,a,b): return -self.AND(-a,-b)
    def advance(self,h,x):
        return [1]+[self.OR(h[i],self.AND(x,h[i-1])) for i in range(1,len(h))]
    def count(self,l,k):
        h=[1]+[-1]*k
        for x in l: h=self.advance(h,x)
        return h
    def step(self,S,op,dp=False):
        child={}; hit=[]
        for line in self.lines[op]:
            h=-1
            for e in line:
                old=S.get(e,-1)
                z=self.AND(self.B[e] if dp else old,h)
                if z!=-1: child[e]=z
                h=self.OR(h,old)
            if h!=-1: hit.append(h)
        return child,hit
    def setup(self,m,tab):
        B=lambda i,j:self.B[key(i,j)]
        for a,b,c,d in combinations(V,4): self.c(B(a,b),B(b,c),B(c,d),B(a,d))
        P=self.B
        for op in "TRTRTR": P=self.step(P,op,True)[0]
        for z in P.values(): self.c(-z)
        budget=129-m
        def rec(S,o,i,h):
            if o+i==6:
                for z in S.values(): self.c(-z)
                self.c(h[-1])
                return
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                child,hit=self.step(S,op)
                assert len(hit)==24-o-i
                hh=h
                for z in hit:
                    self.c(z,-hh[-1])
                    if budget: hh=self.advance(hh,-z)
                rec(child,p,q,hh)
        rec(self.B,0,0,[1]+[-1]*budget)

        F={}; A={}
        for (i,j),b in self.B.items():
            f=self.new()
            F[i,j],F[j,i]=f,-f
            for x,y in ((i,j),(j,i)):
                A[x,y]=self.AND(-b,F[x,y])
                for s in range(1,(y-x)%N):
                    u=(x+s)%N
                    self.c(-F[x,y],B(x,u),B(y,u))
        D=m-125
        deficit=[[],[]]; exc=[]; not_tight=[]
        for v in V:
            order=[(v+t)%N for t in range(1,N)]
            for side in range(2):
                arcs=[A[v,j] if not side else A[j,v] for j in order]
                for a,b in combinations(range(24),2):
                    self.c(-arcs[a],-arcs[b],B(order[a],order[b]))
                h=self.count(arcs,8)
                self.c(-h[8]); deficit[side].extend(-h[k] for k in range(1,8))
            pref=[[1]+[-1]*15]
            for j in order: pref.append(self.advance(pref[-1],-B(v,j)))
            end=pref[-1]; tight=end[14]
            self.c(-end[15]); not_tight.append(-tight)
            exc.extend(-end[14-t] for t in range(2*D))
            self.c(end[14-2*D])
            cut=pref[24-v]
            active=[(self.new(),w,c,sk,ext) for w,c,sk,ext in tab
                    if max(0,14-v)<=c<=min(14,24-v)]
            self.c(-tight,*(s for s,*_ in active))
            bits=[self.new() for _ in range(14)]
            for s,w,c,sk,ext in active:
                self.c(-s,tight); self.c(-s,cut[c]); self.c(-s,-cut[c+1])
                for a in range(14): self.c(-s,bits[a] if w>>a&1 else -bits[a])

            # slot[j,a] says j is the (a+1)st red neighbour. Only the
            # tight case uses these channels, so positions with over ten
            # skipped blue neighbours need no slot.
            slot={}
            for t,j in enumerate(order):
                for a in range(max(0,t-10),min(13,t)+1):
                    p=self.AND(pref[t][a],-pref[t][a+1])
                    z=slot[j,a]=self.AND(p,-B(v,j))
                    self.c(-tight,-z,-F[v,j],bits[a])
                    self.c(-tight,-z,F[v,j],-bits[a])

            # H[j,a] is the colour from actual vertex j to abstract
            # red slot a. It has no specified meaning for a self-edge.
            H={(j,a):self.new() for j in order for a in range(14)}
            for (y,a),z in slot.items():
                for j in order:
                    if j==y: continue
                    b=B(j,y); h=H[j,a]
                    self.c(-z,-h,b); self.c(-z,h,-b)
            R={(a,b):self.new() for a,b in combinations(range(14),2)}
            for (j,a),z in slot.items():
                for b in range(a+1,14):
                    r=R[a,b]; h=H[j,b]
                    self.c(-z,-r,h); self.c(-z,r,-h)
            for s,w,c,sk,ext in active:
                for ab,col in sk.items():
                    if col: self.c(-s,R[ab] if col==2 else -R[ab])

            # Factor word-guard disjunctions; each selector implies its
            # exact cut, so only words consistent with the side matter.
            @lru_cache(None)
            def union(ids):
                if not ids: return -1
                if len(ids)==1: return ids[0]
                k=len(ids)//2
                return self.OR(union(ids[:k]),union(ids[k:]))
            @lru_cache(None)
            def lookup(k,right,mode):
                rows=[(s,ext.get((k,right,mode)))
                      for s,w,c,sk,ext in active
                      if (k<=c if right else k>=c)]
                bad=union(tuple(s for s,r in rows if r is None))
                consequences=[]
                for a in range(14):
                    for col in (1,2):
                        # The detour-free arc already forces these blue
                        # edges directly; only store additional deductions.
                        if col==2 and ((not mode and a<k) or (mode and a>=k)): continue
                        g=union(tuple(s for s,r in rows if r is not None and r[a]==col))
                        if g!=-1: consequences.append((a,col,g))
                return bad,consequences
            for t,j in enumerate(order):
                right=int(j>v)
                for k in range(max(0,t-9),min(t,14)+1):
                    at=self.AND(self.AND(pref[t][k],-pref[t][k+1]),B(v,j))
                    for mode in (0,1):
                        g=self.AND(at,-F[v,j] if mode else F[v,j])
                        bad,cons=lookup(k,right,mode)
                        self.c(-g,-bad)
                        for a,col,wg in cons:
                            self.c(-g,-wg,H[j,a] if col==2 else -H[j,a])
            union.cache_clear(); lookup.cache_clear()
        for seq in deficit:
            h=self.count(seq,D+1); self.c(h[D]); self.c(-h[D+1])
        h=self.count(exc,2*D+1); self.c(h[2*D]); self.c(-h[2*D+1])
        self.d=self.count(not_tight,9)

def rup(C,proof):
    with Minisat22() as ck:
        for c in C:
            if not ck.add_clause(c,no_return=False): return 0
        used=0
        for line in [*proof,"0"]:
            t=line.split()
            if not t or t[0]=="d": continue
            assert t[-1]=="0"
            c=list(map(int,t[:-1]))
            ok,_=ck.propagate(assumptions=[-x for x in c])
            if ok: raise ValueError(("not RUP",used+1,c[:12]))
            used+=1
            if not c or not ck.add_clause(c,no_return=False): return used
    raise ValueError("no contradiction")

def solve(m,dmax,seconds,tab):
    f=Formula(); f.setup(m,tab)
    if dmax is not None: f.c(-f.d[dmax+1])
    C=f.C
    dig=hashlib.sha256()
    for c in C: dig.update((" ".join(map(str,c))+" 0\n").encode())
    tag=(m,dmax)
    print(tag,"variables",f.nv,"clauses",len(C),"base",dig.hexdigest(),flush=True)
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        timer=threading.Timer(seconds,s.interrupt); timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print(tag,"result",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is None: return
        if ans:
            positive=set(s.get_model())
            blue={e for e,x in f.B.items() if x in positive}
            bits="".join("0" if e in blue else "1" for e in pairs)
            print("lex red=1, 300 bits MSB first",f"{int(bits,2):075x}",flush=True)
            red=sum(not any(x in blue for x in ((a,b),(b,c),(c,d),(a,d)))
                    for a,b,c,d in combinations(V,4))
            paths=sum(all(x in blue for x in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
                      for a,b,c,d,e,f,g,h in combinations(V,8))
            print("independent recount",len(blue),red,"/12650",paths,"/1081575",flush=True)
            assert (len(blue),red,paths)==(m,0,0)
            return
        proof=s.get_proof() or []
    count=rup(C,proof)
    print("PROOF-CHECKED",tag,"RUP additions",count,"proof SHA256",
          hashlib.sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)

with tempfile.TemporaryDirectory() as td:
    source=Path(td)/"local.cpp"; so=Path(td)/"local.so"
    source.write_text(cpp)
    cc=shutil.which("c++") or shutil.which("g++")
    assert cc, "local projection compiler unavailable"
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(source),"-o",str(so)],check=True)
    tab=projections(ctypes.CDLL(str(so)))
for m,d,sec in ((129,None,65),(127,3,100),(128,None,32),(127,None,32)):
    solve(m,d,sec,tab)
```
