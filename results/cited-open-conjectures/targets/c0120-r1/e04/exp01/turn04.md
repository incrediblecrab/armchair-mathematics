```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import subprocess, tempfile, time

start = time.monotonic()
end = start + 284

# Exact project-and-lift, with an independent Buchberger-criterion check
# of each returned basis before it is used for lifting or elimination.
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <map>
#include <queue>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
using M=vector<int>; using R=pair<M,M>; using L=vector<R>; using U=uint64_t;
struct Context { int m,cap; vector<int> color; vector<U> bad; };
M subm(const M&a,const M&b){
 M r; r.reserve(a.size());
 set_difference(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r),greater<int>());
 return r;
}
M mulm(const M&a,const M&b){
 M r; r.reserve(a.size()+b.size());
 merge(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r),greater<int>()); return r;
}
bool mondiv(const M&a,const M&b){
 return a.size()<=b.size() && includes(b.begin(),b.end(),a.begin(),a.end(),greater<int>());
}
int wt(const M&a,const vector<int>&w){int z=0; for(int i:a)z+=w[i]; return z;}
struct GB {
 const Context&C; const vector<int>&w;
 L G; vector<vector<int>> idx,occ;
 vector<int> seen; vector<U> col,blk;
 using P=tuple<int,int,int>; priority_queue<P,vector<P>,greater<P>> Q;
 GB(const Context&c,const vector<int>&ww):C(c),w(ww),idx(c.m+1),occ(c.m+1){}
 bool lessm(const M&a,const M&b) const{
  if(!w.empty()){int d=wt(a,w)-wt(b,w); if(d)return d<0;}
  int na=0,nb=0;
  while(na<(int)a.size() && a[na]==C.m)++na;
  while(nb<(int)b.size() && b[nb]==C.m)++nb;
  if(na!=nb)return na<nb;
  if(a.size()!=b.size())return a.size()<b.size();
  return lexicographical_compare(a.rbegin(),a.rend(),b.rbegin(),b.rend());
 }
 int divisor(const M&z) const{
  int last=-1; for(int x:z)if(x!=last){
   last=x; for(int k:idx[x])if(mondiv(G[k].first,z))return k;
  } return -1;
 }
 M nf(M z) const{
  for(int k;(k=divisor(z))!=-1;) z=mulm(subm(z,G[k].first),G[k].second);
  return z;
 }
 void index(int k){
  const auto&a=G[k].first; assert(!a.empty());
  int u=a.front(); for(int x:a)if(idx[x].size()<idx[u].size())u=x;
  idx[u].push_back(k);
 }
 pair<U,U> support(const M&a) const{
  U s=0,b=0; for(int x:a)if(x!=C.m){
   int i=C.color[x];s|=U(1)<<i;b|=C.bad[i];
  } return {s,b};
 }
 bool allowed(U s,U b,U t)const{return !(b&t) && __builtin_popcountll(s|t)<=C.cap;}
 void add(M a,M b){
  if(a==b)return;
  M v=subm(a,b),u=subm(b,a);a=nf(move(v));b=nf(move(u));
  if(a==b)return;
  v=subm(a,b);u=subm(b,a);a=move(v);b=move(u);
  if(lessm(a,b))swap(a,b);
  int k=G.size(); if(k>60000 || Q.size()>800000)throw runtime_error("size limit");
  auto [s,bl]=support(a);
  assert(s && allowed(s,bl,s) && s==support(b).first);
  vector<pair<M,int>> cand;
  int last=-1;for(int x:a)if(x!=last){
   last=x;
   for(int t:occ[x])if(seen[t]!=k){
    seen[t]=k;if(allowed(s,bl,col[t]))cand.emplace_back(subm(G[t].first,a),t);
   }
  }
  sort(cand.begin(),cand.end(),[](const auto&x,const auto&y){
   return x.first.size()==y.first.size()? x<y:x.first.size()<y.first.size();
  });
  vector<const M*> kept;
  for(const auto&z:cand){
   bool red=false;for(auto q:kept)if(mondiv(*q,z.first)){red=true;break;}
   if(!red){kept.push_back(&z.first);Q.emplace(int(a.size()+z.first.size()),k,z.second);}
  }
  last=-1;for(int x:a)if(x!=last){last=x;occ[x].push_back(k);}
  G.emplace_back(move(a),move(b));col.push_back(s);blk.push_back(bl);seen.push_back(-1);
  index(k);
 }
 L run(const L&in){
  for(const auto&r:in)add(r.first,r.second);
  while(!Q.empty()){
   auto [d,i,k]=Q.top();Q.pop();
   const auto&[a,b]=G[i];const auto&[c,e]=G[k];
   M x=mulm(b,subm(c,a)),y=mulm(e,subm(a,c)); add(move(x),move(y));
  }
  L old;old.swap(G);sort(old.begin(),old.end());
  for(auto&v:idx)v.clear();
  for(auto&r:old)if(divisor(r.first)==-1){G.push_back(move(r));index(G.size()-1);}
  for(auto&r:G)r.second=nf(r.second);

  // No chain or minimal-lcm shortcut in this verification. Disjoint
  // leading monomials alone are skipped by the product criterion.
  for(const auto&r:in)assert(nf(r.first)==nf(r.second));
  for(auto&v:occ)v.clear();
  col.clear();seen.assign(G.size(),-1);
  for(int k=0;k<(int)G.size();k++){
   const auto&[a,b]=G[k]; auto [s,bl]=support(a);col.push_back(s);
   assert(lessm(b,a));
   int last=-1;for(int x:a)if(x!=last){
    last=x;
    for(int t:occ[x])if(seen[t]!=k){
     seen[t]=k;if(!allowed(s,bl,col[t]))continue;
     const auto&[c,e]=G[t];
     assert(nf(mulm(b,subm(c,a)))==nf(mulm(e,subm(a,c))));
    }
   }
   last=-1;for(int x:a)if(x!=last){last=x;occ[x].push_back(k);}
  }
  return move(G);
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int nc,m,nr,cap;cin>>nc>>m>>nr>>cap;assert(nc<64);
 Context C{m,cap,vector<int>(m),vector<U>(nc)};
 for(auto&v:C.bad)cin>>v;
 vector<M> blocks(nc);
 for(int i=0;i<m;i++){cin>>C.color[i];blocks[C.color[i]].push_back(i);}
 L G;vector<int> lex;
 for(int k=0;k<nr;k++){
  vector<int>w(m+1,0);for(int i=0;i<m;i++)cin>>w[i];
  vector<M> next;
  for(const auto&ids:blocks){
   map<int,M> by;for(int x:ids)by[w[x]].push_back(x);
   for(auto&kv:by){
    int u=kv.second.front();
    if(u!=ids.front())G.emplace_back(M{u},M{ids.front()});
    next.push_back(move(kv.second));
   }
  }
  blocks.swap(next);
  bool changed=false;for(const auto&r:G)if(wt(r.first,w)!=wt(r.second,w))changed=true;
  if(!changed)continue;
  L lifted=GB(C,w).run(G);
  for(auto&r:lifted){
   int h=wt(r.first,w)-wt(r.second,w);assert(h>=0);r.second.insert(r.second.begin(),h,m);
  }
  L elim=GB(C,lex).run(lifted);G.clear();
  for(auto&r:elim)if(r.first.front()!=m && (r.second.empty() || r.second.front()!=m))
   G.push_back(move(r));
 }
 for(const auto&ids:blocks)for(size_t k=1;k<ids.size();k++)G.emplace_back(M{ids[k]},M{ids[0]});
 cout<<G.size()<<'\n';
 for(const auto&[a,b]:G){
  cout<<a.size()<<' '<<b.size();for(int x:a)cout<<' '<<x;for(int x:b)cout<<' '<<x;cout<<'\n';
 }
}
'''

def edge(x,y): return min(x,y),max(x,y)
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

def reps(N):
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
    Fs=sorted((P(S[i]) for i in p),key=len)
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
            if "size limit" in proc.stderr:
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
            if (p,off) not in queried:
                queried[p,off]=fullslice(T,P,S,p,off,j); nf+=1
            row=queried[p,off]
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

def branches(T):
    return sum(all(e in T for e in combinations(v,2))
               for v in combinations(sorted(set(x for e in T for x in e)),3))

with tempfile.TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"lift")
    subprocess.run(["c++","-O2","-std=c++17","-x","c++","-","-o",exe],
                   input=cpp,text=True,check=True)
    test=((0,2),(0,3),(3,6),(3,7),(4,6))
    ok,h,k=runseed(exe,8,test,colors(8,test),5,end,8)
    assert ok and h[2]>=1
    for N,T,(a,b,c),secs in [
      (10,((0,3),(3,6),(0,6),(0,2),(3,5),(6,8),(6,9)),(0,3,6),40),
      (11,((0,4),(4,7),(0,7),(0,2),(0,3),(4,6),(7,9),(7,10)),(0,4,7),82)]:
        arms=(range(a+1,b),range(b+1,c),range(c+1,N))
        S=[edge(x,y) for A,B in combinations(arms,2) for x in A for y in B]
        runseed(exe,N,T,S,4,min(end,time.monotonic()+secs),secs/len(T)+2)
    rs=sorted(reps(9),key=lambda T:(-branches(T),T))
    total=Counter(); passed=[]; fibers=0
    for T in rs:
        if time.monotonic()>end-1: break
        ok,h,k=runseed(exe,9,T,colors(9,T),6,end,6)
        total.update(h); fibers+=k
        if ok: passed.append(T)
    print("A6 full atlas:",len(passed),"of",len(rs),"initial orbits complete;",
          "jumps on completed directions",sorted(total.items()),"long fibers",fibers,flush=True)
    for T in sorted(reps(10),key=lambda T:(-branches(T),T)):
        if time.monotonic()>end-2: break
        runseed(exe,10,T,colors(10,T),7,end,7)
```
