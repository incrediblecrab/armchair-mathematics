```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import shutil, subprocess, tempfile, time

start = time.monotonic()
end = start + 284
compiler = next((p for x in ("g++", "clang++", "c++") if (p := shutil.which(x))), None)
if not compiler:
    print("No C++ accelerator; no new cases claimed.")
    raise SystemExit

# Buchberger on binomials, in the nonnegative monoid. A monomial is a
# descending list of variable IDs, including repetitions. The extra
# variable (largest ID) is the elimination slack, never a Laurent term.
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <iterator>
#include <map>
#include <queue>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using M=vector<int>;
using R=pair<M,M>;
using Rules=vector<R>;
using U=uint64_t;
struct Ctx {
 int m,cap; vector<int> color; vector<U> bad;
};
M diff(const M&a,const M&b){
 M r; r.reserve(a.size());
 set_difference(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r),greater<int>());
 return r;
}
M prod(const M&a,const M&b){
 M r; r.reserve(a.size()+b.size());
 merge(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r),greater<int>());
 return r;
}
bool divides(const M&a,const M&b){
 return a.size()<=b.size() && includes(b.begin(),b.end(),a.begin(),a.end(),greater<int>());
}
int wt(const M&a,const vector<int>&w){
 int z=0; for(int x:a) z+=w[x]; return z;
}
struct GB {
 const Ctx& C; const vector<int>& w; Rules G;
 vector<vector<int>> idx,occ; vector<U> colors;
 vector<int> seen;
 using Pair=tuple<int,int,int>;
 priority_queue<Pair,vector<Pair>,greater<Pair>> Q;
 GB(const Ctx& c,const vector<int>& ww):C(c),w(ww),idx(c.m+1),occ(c.m+1){}
 int divisor(const M&z) const {
  int last=-1;
  for(int x:z) if(x!=last){
   last=x; for(int i:idx[x]) if(divides(G[i].first,z)) return i;
  }
  return -1;
 }
 M nf(M z) const {
  for(int i;(i=divisor(z))!=-1;)
   z=prod(diff(z,G[i].first),G[i].second);
  return z;
 }
 void index(int i){
  const M&a=G[i].first; assert(!a.empty());
  int best=a.front(); for(int x:a) if(idx[x].size()<idx[best].size()) best=x;
  idx[best].push_back(i);
 }
 void add(M a,M b){
  if(a==b) return;
  M v=diff(a,b),u=diff(b,a);
  a=nf(move(v)); b=nf(move(u)); if(a==b) return;
  v=diff(a,b); u=diff(b,a); a=move(v); b=move(u);
  int d=w.empty()?0:wt(a,w)-wt(b,w);
  if(d<0 || (d==0 && a<b)) swap(a,b);
  int n=G.size(); if(n>90000 || Q.size()>1200000) throw runtime_error("GB size");
  U cols=0,blocked=0;
  for(int x:a) if(x!=C.m){
   int i=C.color[x]; cols|=U(1)<<i; blocked|=C.bad[i];
  }
  assert(cols && !(cols&blocked) && __builtin_popcountll(cols)<=C.cap);
  vector<pair<M,int>> cand;
  int last=-1;
  for(int x:a) if(x!=last){
   last=x;
   for(int i:occ[x]) if(seen[i]!=n){
    seen[i]=n;
    if((colors[i]&blocked) || __builtin_popcountll(colors[i]|cols)>C.cap) continue;
    cand.emplace_back(diff(G[i].first,a),i);
   }
  }
  sort(cand.begin(),cand.end(),[](const auto&x,const auto&y){
   if(x.first.size()!=y.first.size()) return x.first.size()<y.first.size();
   return x<y;
  });
  // Minimal new lcms suffice: the old-old pair is retained or was
  // already accounted for when the older leading monomial was added.
  vector<const M*> kept;
  for(const auto& z:cand){
   bool redundant=false;
   for(auto r:kept) if(divides(*r,z.first)){redundant=true;break;}
   if(!redundant){
    kept.push_back(&z.first);
    Q.emplace(int(a.size()+z.first.size()),n,z.second);
   }
  }
  last=-1; for(int x:a) if(x!=last){last=x;occ[x].push_back(n);}
  G.emplace_back(move(a),move(b)); colors.push_back(cols); seen.push_back(-1);
  index(n);
 }
 Rules run(const Rules& in){
  for(const R&r:in) add(r.first,r.second);
  while(!Q.empty()){
   auto [d,i,k]=Q.top(); Q.pop();
   const auto& [a,b]=G[i]; const auto& [c,e]=G[k];
   M x=prod(b,diff(c,a)), y=prod(e,diff(a,c));
   add(move(x),move(y));
  }
  Rules old; old.swap(G); sort(old.begin(),old.end());
  for(auto&bucket:idx) bucket.clear();
  for(auto&r:old) if(divisor(r.first)==-1){
   G.push_back(move(r));index(G.size()-1);
  }
  Rules out; for(auto&r:G) out.emplace_back(r.first,nf(r.second));
  return out;
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int nc,m,nr,cap; cin>>nc>>m>>nr>>cap;
 Ctx C{m,cap,vector<int>(m),vector<U>(nc)};
 for(auto&v:C.bad) cin>>v;
 vector<M> blocks(nc);
 for(int i=0;i<m;i++){cin>>C.color[i];blocks[C.color[i]].push_back(i);}
 Rules G; vector<int> lex;
 for(int t=0;t<nr;t++){
  vector<int>w(m+1,0);for(int i=0;i<m;i++)cin>>w[i];
  vector<M> next;
  for(auto&ids:blocks){
   map<int,M> by;
   for(int x:ids) by[w[x]].push_back(x);
   for(auto&kv:by){
    int x=kv.second.front();
    if(x!=ids.front()) G.emplace_back(M{x},M{ids.front()});
    next.push_back(move(kv.second));
   }
  }
  blocks.swap(next);
  bool changed=false;for(auto&r:G) if(wt(r.first,w)!=wt(r.second,w)) changed=true;
  if(!changed)continue;
  Rules lifted=GB(C,w).run(G);
  for(auto&r:lifted){
   int h=wt(r.first,w)-wt(r.second,w);assert(h>=0);
   r.second.insert(r.second.begin(),h,m);
  }
  Rules elim=GB(C,lex).run(lifted);
  G.clear();
  for(auto&r:elim) if(r.first.front()!=m && (r.second.empty() || r.second.front()!=m))
   G.push_back(move(r));
 }
 for(auto&ids:blocks)for(size_t k=1;k<ids.size();k++)
  G.emplace_back(M{ids[k]},M{ids.front()});
 cout<<G.size()<<'\n';
 for(auto&[a,b]:G){
  cout<<a.size()<<' '<<b.size();
  for(int x:a)cout<<' '<<x;
  for(int x:b)cout<<' '<<x;
  cout<<'\n';
 }
}
'''

def edge(x,y): return (min(x,y),max(x,y))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

def mul(F,G):
    R=Counter()
    for v,h in F.items():
        for w,k in G.items():
            R[tuple(x+y for x,y in zip(v,w))]+=h*k
    return R

@lru_cache(None)
def triang(a,b):
    if b-a<=1: return ((),)
    return tuple(tuple(sorted(L+R+(((a,k),) if k>a+1 else ())+
                              (((k,b),) if b>k+1 else ())))
                 for k in range(a+1,b) for L in triang(a,k) for R in triang(k,b))

def transform(N,s,k,e): return edge((s*e[0]+k)%N,(s*e[1]+k)%N)
def image(N,s,k,T): return tuple(sorted(transform(N,s,k,e) for e in T))

def allreps(N):
    return [T for T in sorted(triang(0,N-1))
            if all(T<=image(N,s,k,T) for s in (-1,1) for k in range(N))]

def colors(N,T):
    return tuple(e for e in combinations(range(N),2)
                 if e[1]-e[0] not in (1,N-1) and e not in T)

def ptolemy(N,T):
    z=(0,)*len(T)
    @lru_cache(None)
    def P(e):
        a,b=e
        if b-a in (1,N-1): return {z:1}
        if e in T: return {tuple(int(d==e) for d in T):1}
        f=next(d for d in T if cross(d,e)); c,d=f; i=T.index(f)
        F=mul(P(edge(a,c)),P(edge(b,d)))
        F.update(mul(P(edge(a,d)),P(edge(b,c))))
        return {v[:i]+(v[i]-1,)+v[i+1:]:h for v,h in F.items()}
    for a,b,c,d in combinations(range(N),4):
        F=mul(P((a,b)),P((c,d)))
        F.update(mul(P((a,d)),P((b,c))))
        assert F==mul(P((a,c)),P((b,d)))
    return P

def fullslice(T,P,S,p,off,j):
    axes=[k for k in range(len(T)) if k!=j]
    Fs=sorted([P(S[i]) for i in p],key=len)
    lo=[sum(min(v[i] for v in F) for F in Fs) for i in axes]
    hi=[sum(max(v[i] for v in F) for F in Fs) for i in axes]
    C={(0,)*len(T):1}
    for F in Fs:
        lo=[a-min(v[i] for v in F) for a,i in zip(lo,axes)]
        hi=[a-max(v[i] for v in F) for a,i in zip(hi,axes)]
        C={v:h for v,h in mul(C,F).items()
           if all(l<=b-v[i]<=u for i,b,l,u in zip(axes,off,lo,hi))}
    return sorted((v[j],h) for v,h in C.items())

def runseed(exe,N,T,S,cap,stop,per):
    S=tuple(sorted(S)); P=ptolemy(N,T)
    sy=[(s,k) for s in (-1,1) for k in range(N)
        if image(N,s,k,T)==tuple(sorted(T)) and image(N,s,k,S)==S]
    cols=[(i,v) for i,e in enumerate(S) for v in sorted(P(e))]
    bad=[sum(1<<i for i,f in enumerate(S) if cross(e,f)) for e in S]
    rows=[]
    for r in range(len(T)):
        lo=[min(v[r] for v in P(e)) for e in S]
        rows.append([v[r]-lo[i] for i,v in cols])
    done=set(); H=Counter(); nf=0; best=None; skipped=[]
    for j in range(len(T)):
        orbit={transform(N,s,k,T[j]) for s,k in sy}
        if T[j]!=min(orbit): continue
        budget=min(per,stop-time.monotonic())
        if budget<0.05: break
        ws=sorted((w for r,w in enumerate(rows) if r!=j and any(w)),key=lambda w:(sum(w),w))
        data=[[len(S),len(cols),len(ws),cap],bad,[i for i,v in cols],*ws]
        inp="\n".join(" ".join(map(str,row)) for row in data)+"\n"
        try:
            proc=subprocess.run([exe],input=inp,capture_output=True,text=True,timeout=budget)
        except subprocess.TimeoutExpired:
            skipped.append((T[j],"time")); continue
        if proc.returncode:
            if "GB size" in proc.stderr:
                skipped.append((T[j],"size"));continue
            raise RuntimeError(proc.stderr)
        lines=proc.stdout.splitlines(); assert len(lines)==int(lines[0])+1
        moves=[]
        for line in lines[1:]:
            a,b,*ids=map(int,line.split()); assert a==b>0 and len(ids)==a+b
            A,B=ids[:a],ids[a:]
            p=tuple(sorted(cols[x][0] for x in A))
            assert p==tuple(sorted(cols[x][0] for x in B))
            assert len(set(p))<=cap and not any(bad[i]&(1<<k) for i,k in combinations(p,2))
            v=tuple(map(sum,zip(*(cols[x][1] for x in A))))
            w=tuple(map(sum,zip(*(cols[x][1] for x in B))))
            off=v[:j]+v[j+1:]; assert off==w[:j]+w[j+1:]
            jump=abs(v[j]-w[j]); H[a,jump]+=1
            if jump>=2: moves.append((a,p,off,v[j],w[j]))
        queried={}
        for d,p,off,q,r in sorted(moves):
            key=p,off
            if key not in queried:
                queried[key]=fullslice(T,P,S,p,off,j); nf+=1
            row=queried[key]
            assert q in dict(row) and r in dict(row)
            cert=(N,T,T[j],tuple(sorted(Counter(S[i] for i in p).items())),off,row)
            if len(row)!=row[-1][0]-row[0][0]+1:
                print("GAP",cert,flush=True);raise SystemExit
            merit=(len(set(p)),abs(q-r),d)
            if best is None or merit>best[0]: best=merit,cert
        done.update(orbit)
    jh=Counter()
    for (d,g),n in H.items(): jh[g]+=n
    print("A"+str(N-3),"T",T,"colors/cap",(len(S),cap),
          "done",sorted(done),"unfinished",sorted(set(T)-done),"limits",skipped,
          "jumps",sorted(jh.items()),"maxdeg",max((d for d,g in H),default=0),
          "long fibers",nf,"best",best,"sec",round(time.monotonic()-start,1),flush=True)
    return len(done)==len(T),jh,nf

def branches(T): return sum(all(e in T for e in combinations(v,2))
                            for v in combinations(sorted(set(x for e in T for x in e)),3))

with tempfile.TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"lift")
    subprocess.run([compiler,"-O2","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    # Calibrate on an A5 case with a known jump of two and full (1,2,1) fiber.
    test=((0,2),(0,3),(3,6),(3,7),(4,6))
    ok,h,k=runseed(exe,8,test,colors(8,test),5,end,7)
    assert ok and h[2]>=1
    # Finish the previously costly simultaneous three-/four-arm-factor tests.
    for N,T,(a,b,c),secs in [
      (10,((0,3),(3,6),(0,6),(0,2),(3,5),(6,8),(6,9)),(0,3,6),40),
      (11,((0,4),(4,7),(0,7),(0,2),(0,3),(4,6),(7,9),(7,10)),(0,4,7),82)]:
        arms=(range(a+1,b),range(b+1,c),range(c+1,N))
        S=[edge(x,y) for A,B in combinations(arms,2) for x in A for y in B]
        runseed(exe,N,T,S,4,min(end,time.monotonic()+secs),secs/len(T)+2)
    # Rank six: all compatible factors and powers, not just arm diagonals.
    rs=sorted(allreps(9),key=lambda T:(-branches(T),T))
    total=Counter(); passed=[]; fibers=0
    for T in rs:
        if time.monotonic()>end-1: break
        ok,h,k=runseed(exe,9,T,colors(9,T),6,end,6)
        total.update(h); fibers+=k
        if ok: passed.append(T)
    print("A6 full atlas:",len(passed),"of",len(rs),"initial orbits complete;",
          "jumps on completed directions",sorted(total.items()),"long fibers",fibers,flush=True)
    # If time remains, try the maximally branched A7 seeds, all targets.
    for T in sorted(allreps(10),key=lambda T:(-branches(T),T)):
        if time.monotonic()>end-2: break
        runseed(exe,10,T,colors(10,T),7,end,7)
```
