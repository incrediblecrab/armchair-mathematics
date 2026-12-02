```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import subprocess, tempfile, time

start = time.monotonic()
end = start + 282

# Project-and-lift with exact binomial arithmetic. For each intermediate
# GB, verify the input generators and all compatible nontrivial S-pairs.
src = r'''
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
struct Ctx { int m,cap; vector<int> color; vector<U> bad; };
M sub(const M&a,const M&b){
 M r; r.reserve(a.size());
 set_difference(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r),greater<int>());
 return r;
}
M prod(const M&a,const M&b){
 M r; r.reserve(a.size()+b.size());
 merge(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r),greater<int>()); return r;
}
bool md(const M&a,const M&b){
 return a.size()<=b.size() && includes(b.begin(),b.end(),a.begin(),a.end(),greater<int>());
}
int wt(const M&a,const vector<int>&w){int z=0; for(int i:a)z+=w[i]; return z;}
struct GB {
 const Ctx&C; const vector<int>&w; L G;
 vector<vector<int>> idx,occ; vector<int> seen; vector<U> col;
 using P=tuple<int,int,int>; priority_queue<P,vector<P>,greater<P>> Q;
 GB(const Ctx&c,const vector<int>&v):C(c),w(v),idx(c.m+1),occ(c.m+1){}
 bool lessm(const M&a,const M&b) const{
  if(!w.empty()){int d=wt(a,w)-wt(b,w);if(d)return d<0;}
  int i=0,j=0;
  while(i<(int)a.size() && a[i]==C.m)++i;
  while(j<(int)b.size() && b[j]==C.m)++j;
  if(i!=j)return i<j;
  if(a.size()!=b.size())return a.size()<b.size();
  return lexicographical_compare(a.rbegin(),a.rend(),b.rbegin(),b.rend());
 }
 int divisor(const M&z) const{
  int last=-1;for(int x:z)if(x!=last){
   last=x;for(int k:idx[x])if(md(G[k].first,z))return k;
  }return -1;
 }
 M nf(M z) const{
  for(int k;(k=divisor(z))!=-1;)z=prod(sub(z,G[k].first),G[k].second);
  return z;
 }
 void index(int k){
  const M&a=G[k].first;assert(!a.empty());int best=a[0];
  for(int x:a)if(idx[x].size()<idx[best].size())best=x;
  idx[best].push_back(k);
 }
 pair<U,U> support(const M&a)const{
  U s=0,b=0;for(int x:a)if(x!=C.m){
   int i=C.color[x];s|=U(1)<<i;b|=C.bad[i];
  }return {s,b};
 }
 bool allow(U s,U b,U t)const{return !(b&t) && __builtin_popcountll(s|t)<=C.cap;}
 void add(M a,M b){
  if(a==b)return;
  M v=sub(a,b),u=sub(b,a);a=nf(move(v));b=nf(move(u));if(a==b)return;
  v=sub(a,b);u=sub(b,a);a=move(v);b=move(u);if(lessm(a,b))swap(a,b);
  int k=G.size();if(k>60000 || Q.size()>800000)throw runtime_error("size limit");
  auto [s,bl]=support(a);assert(s && allow(s,bl,s) && s==support(b).first);
  vector<pair<M,int>> cand;int last=-1;
  for(int x:a)if(x!=last){
   last=x;for(int i:occ[x])if(seen[i]!=k){
    seen[i]=k;if(allow(s,bl,col[i]))cand.emplace_back(sub(G[i].first,a),i);
   }
  }
  sort(cand.begin(),cand.end(),[](const auto&x,const auto&y){
   return x.first.size()==y.first.size()?x<y:x.first.size()<y.first.size();
  });
  vector<const M*> kept;
  for(auto&z:cand){
   bool red=false;for(auto q:kept)if(md(*q,z.first)){red=true;break;}
   if(!red){kept.push_back(&z.first);Q.emplace(a.size()+z.first.size(),k,z.second);}
  }
  last=-1;for(int x:a)if(x!=last){last=x;occ[x].push_back(k);}
  G.emplace_back(move(a),move(b));col.push_back(s);seen.push_back(-1);index(k);
 }
 L run(const L&in){
  for(const auto&r:in)add(r.first,r.second);
  while(!Q.empty()){
   auto [d,i,k]=Q.top();Q.pop();
   const auto&[a,b]=G[i];const auto&[c,e]=G[k];
   M x=prod(b,sub(c,a)),y=prod(e,sub(a,c));add(move(x),move(y));
  }
  L old;old.swap(G);sort(old.begin(),old.end());for(auto&v:idx)v.clear();
  for(auto&r:old)if(divisor(r.first)==-1){G.push_back(move(r));index(G.size()-1);}
  for(auto&r:G)r.second=nf(r.second);
  for(auto&r:in)assert(nf(r.first)==nf(r.second));
  for(auto&v:occ)v.clear();seen.assign(G.size(),-1);col.clear();
  for(int k=0;k<(int)G.size();k++){
   const auto&[a,b]=G[k];auto [s,bl]=support(a);col.push_back(s);assert(lessm(b,a));
   int last=-1;for(int x:a)if(x!=last){
    last=x;for(int i:occ[x])if(seen[i]!=k){
     seen[i]=k;if(!allow(s,bl,col[i]))continue;
     const auto&[c,e]=G[i];
     assert(nf(prod(b,sub(c,a)))==nf(prod(e,sub(a,c))));
    }
   }
   last=-1;for(int x:a)if(x!=last){last=x;occ[x].push_back(k);}
  }
  return move(G);
 }
};
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);int n,m,nr,cap;cin>>n>>m>>nr>>cap;
 assert(n<64);Ctx C{m,cap,vector<int>(m),vector<U>(n)};
 for(auto&v:C.bad)cin>>v;vector<M> blocks(n);
 for(int i=0;i<m;i++){cin>>C.color[i];blocks[C.color[i]].push_back(i);}
 L G;vector<int> lex;
 for(int k=0;k<nr;k++){
  vector<int>w(m+1,0);for(int i=0;i<m;i++)cin>>w[i];
  vector<M> next;
  for(auto&ids:blocks){
   map<int,M> by;for(int x:ids)by[w[x]].push_back(x);
   for(auto&kv:by){
    int u=kv.second.front();if(u!=ids.front())G.emplace_back(M{u},M{ids.front()});
    next.push_back(move(kv.second));
   }
  }
  blocks.swap(next);bool changed=false;
  for(auto&r:G)if(wt(r.first,w)!=wt(r.second,w))changed=true;
  if(!changed)continue;
  L lifted=GB(C,w).run(G);
  for(auto&r:lifted){
   int h=wt(r.first,w)-wt(r.second,w);assert(h>=0);r.second.insert(r.second.begin(),h,m);
  }
  L elim=GB(C,lex).run(lifted);G.clear();
  for(auto&r:elim)if(r.first.front()!=m && (r.second.empty() || r.second.front()!=m))
   G.push_back(move(r));
 }
 for(auto&ids:blocks)for(size_t k=1;k<ids.size();k++)G.emplace_back(M{ids[k]},M{ids[0]});
 cout<<G.size()<<'\n';
 for(auto&[a,b]:G){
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
def expansion(N,T):
    zero=(0,)*len(T)
    assert len(T)==N-3 and not any(cross(e,f) for e,f in combinations(T,2))
    @lru_cache(None)
    def P(e):
        a,b=e
        if b-a in (1,N-1): return {zero:1}
        if e in T: return {tuple(int(d==e) for d in T):1}
        f=next(d for d in T if cross(e,d)); c,d=f; i=T.index(f)
        F=mul(P(edge(a,c)),P(edge(b,d)))
        F.update(mul(P(edge(a,d)),P(edge(b,c))))
        return {v[:i]+(v[i]-1,)+v[i+1:]:h for v,h in F.items()}
    for a,b,c,d in combinations(range(N),4):
        F=mul(P((a,b)),P((c,d))); F.update(mul(P((a,d)),P((b,c))))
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

def calculate(exe,N,T,S,cap,j,timeout):
    P=expansion(N,T)
    cols=[(i,v) for i,e in enumerate(S) for v in sorted(P(e))]
    bad=[sum(1<<i for i,f in enumerate(S) if cross(e,f)) for e in S]
    rows=[]
    for r in range(len(T)):
        if r==j: continue
        lo=[min(v[r] for v in P(e)) for e in S]
        w=[v[r]-lo[i] for i,v in cols]
        if any(w): rows.append(w)
    rows.sort(key=lambda w:(sum(w),w))
    lines=[[len(S),len(cols),len(rows),cap],bad,[i for i,v in cols],*rows]
    proc=subprocess.run([exe],input="\n".join(" ".join(map(str,row)) for row in lines)+"\n",
                        text=True,capture_output=True,timeout=timeout)
    if proc.returncode: raise RuntimeError(proc.stderr)
    raw=proc.stdout.splitlines(); assert len(raw)==int(raw[0])+1
    H=Counter(); long=[]; queries={}; best=None
    for line in raw[1:]:
        a,b,*ids=map(int,line.split()); assert a==b>0 and len(ids)==a+b
        A,B=ids[:a],ids[a:]
        p=tuple(sorted(cols[x][0] for x in A))
        assert p==tuple(sorted(cols[x][0] for x in B))
        assert len(set(p))<=cap and not any(bad[i]&(1<<k) for i,k in combinations(p,2))
        v=tuple(map(sum,zip(*(cols[x][1] for x in A))))
        w=tuple(map(sum,zip(*(cols[x][1] for x in B))))
        off=v[:j]+v[j+1:]; assert off==w[:j]+w[j+1:]
        jump=abs(v[j]-w[j]); H[a,jump]+=1
        if jump>=2: long.append((a,p,off,v[j],w[j]))
    for d,p,off,q,r in sorted(long):
        if (p,off) not in queries: queries[p,off]=fullslice(T,P,S,p,off,j)
        row=queries[p,off]
        assert q in dict(row) and r in dict(row)
        cert=(N,T,T[j],sorted(Counter(S[i] for i in p).items()),off,row)
        if len(row)!=row[-1][0]-row[0][0]+1:
            print("COUNTEREXAMPLE",cert,flush=True); raise SystemExit
        merit=len(set(p)),abs(q-r),d
        if best is None or merit>best[0]: best=merit,cert
    return H,len(queries),best

def allcolors(N,T):
    return tuple(e for e in combinations(range(N),2)
                 if e[1]-e[0] not in (1,N-1) and e not in T)

def armcolors(N,b,c):
    arms=(range(1,b),range(b+1,c),range(c+1,N))
    return tuple(sorted(edge(x,y) for A,B in combinations(arms,2) for x in A for y in B))

def image(N,s,k,e): return edge((s*e[0]+k)%N,(s*e[1]+k)%N)

def run(exe,N,T,S,cap,directions,per,split=False):
    S=tuple(sorted(S)); P=expansion(N,T)
    sym=[(s,k) for s in (-1,1) for k in range(N)
         if {image(N,s,k,e) for e in T}==set(T) and {image(N,s,k,e) for e in S}==set(S)]
    pieces=[S]
    if split:
        # Exact cover: a compatible family either omits e, or all its
        # members are compatible with e. No multiplicity restriction.
        for _ in range(3):
            block=max(pieces,key=lambda B:sum(len(P(e)) for e in B))
            e=max(block,key=lambda e:len(P(e))*sum(len(P(f)) for f in block if cross(e,f)))
            if not any(cross(e,f) for f in block): break
            pieces.remove(block)
            pieces.extend([tuple(f for f in block if f!=e),
                           tuple(f for f in block if not cross(e,f))])
    done=set(); misses=[]; H=Counter(); nf=0; best=None
    for e in directions:
        if e in done: continue
        stop=min(end,time.monotonic()+per)
        if stop-time.monotonic()<0.1: break
        counts=Counter(); n=0; ex=None
        for B in pieces:
            budget=stop-time.monotonic()
            if budget<=0: break
            try: h,f,x=calculate(exe,N,T,B,cap,T.index(e),budget)
            except subprocess.TimeoutExpired: break
            counts.update(h); n+=f
            if x and (ex is None or x[0]>ex[0]): ex=x
        else:
            done.update(image(N,s,k,e) for s,k in sym)
            H.update(counts); nf+=n
            if ex and (best is None or ex[0]>best[0]): best=ex
            continue
        misses.append(e)
    jh=Counter()
    for (d,g),n in H.items(): jh[g]+=n
    print("A"+str(N-3),"seed",T,"pool/cap",len(S),cap,"cover block sizes",list(map(len,pieces)),
          "certified",sorted(done),"unfinished requested",sorted(set(directions)-done),
          "jump counts",sorted(jh.items()),"max degree",max((d for d,g in H),default=0),
          "long fibers",nf,"best",best,"seconds",round(time.monotonic()-start,1),flush=True)
    return done

with tempfile.TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"lift")
    subprocess.run(["c++","-O2","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    T=((0,2),(0,3),(3,8),(4,7),(4,8),(5,7))
    need={(0,2),(5,7)}
    done=run(exe,9,T,allcolors(9,T),6,sorted(need),32)
    if need-done:
        done|=run(exe,9,T,allcolors(9,T),6,sorted(need-done),35,True)
    if need<=done:
        print("Together with run 4: A6 gap-free in every direction for all 429^2 ordered labeled seed pairs and all powers.",flush=True)
    T=((0,4),(4,7),(0,7),(0,2),(0,3),(4,6),(7,9),(7,10))
    S=armcolors(11,4,7); need={(0,2),(0,7),(4,6)}
    done=run(exe,11,T,S,4,sorted(need),38,True)
    if need-done:
        done|=run(exe,11,T,S,4,sorted(need-done),47)
    if need<=done:
        print("Together with run 4: all eight directions, all 1071 compatible arm quadruples and subfamilies, all powers.",flush=True)
    # Finish the two single-direction omissions in the A7 atlas fragment.
    for T,e in [
        (((0,2),(0,3),(0,4),(0,8),(4,6),(4,8),(6,8)),(6,8)),
        (((0,2),(0,3),(0,6),(0,8),(3,5),(3,6),(6,8)),(3,5))]:
        run(exe,10,T,allcolors(10,T),7,[e],18,True)
    # Change the arm triangulations. Test both a different A8 central
    # triangle configuration and an odd-rank configuration where the
    # off-axis projection can have collisions even at a fixed score.
    for N,T,b,c,per in [
        (11,((0,4),(4,7),(0,7),(0,2),(2,4),(4,6),(7,9),(0,9)),4,7,17),
        (10,((0,4),(4,7),(0,7),(0,2),(2,4),(4,6),(7,9)),4,7,12)]:
        if time.monotonic()>end-1: break
        S=armcolors(N,b,c)
        print("new arm pool",N,S,"compatible quadruples",
              sum(all(not cross(e,f) for e,f in combinations(B,2)) for B in combinations(S,4)),
              flush=True)
        run(exe,N,T,S,4,T,per,True)
```
