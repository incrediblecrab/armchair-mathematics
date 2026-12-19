```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import ctypes as C, ctypes.util, subprocess, time, itertools, re, hashlib

cpp = r'''
#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <utility>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using U=uint64_t;
using B=array<U,8>;
constexpr int W=(19683+63)/64;
using L=array<array<U,W>,3>;
bool has(const B&a,int m){return (a[m/64]>>(m%64))&1;}
void put(B&a,int m){a[m/64]|=U(1)<<(m%64);}
B meet(const B&a,const B&b){B z;for(int k=0;k<8;k++)z[k]=a[k]&b[k];return z;}
bool sub(const B&a,const B&b){for(int k=0;k<8;k++)if(a[k]&~b[k])return false;return true;}
int card(const B&a){int n=0;for(U u:a)n+=__builtin_popcountll(u);return n;}
int dist(const B&a,const B&b){int n=0;for(int k=0;k<8;k++)n+=__builtin_popcountll(a[k]^b[k]);return n;}
vector<B> minimal(vector<B>&v){
    sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
    vector<pair<int,int>> q;for(int j=0;j<(int)v.size();j++)q.emplace_back(card(v[j]),j);
    sort(q.begin(),q.end());vector<B> r;
    for(auto p:q){const B&a=v[p.second];bool drop=false;
        for(const B&b:r)if(sub(b,a)){drop=true;break;}
        if(!drop)r.push_back(a);
    }
    return r;
}
vector<B> menus;
struct Node {B p; int n,left=-1,right=-1,leaf=-1;};
vector<Node> tree;
int build(vector<int> ids){
    int n=ids.size(),k=tree.size();B p=menus[ids[0]];
    for(int i:ids)p=meet(p,menus[i]);
    tree.push_back({p,n});
    if(n==1){tree[k].leaf=ids[0];return k;}
    auto far=[&](int a){int r=a,d=-1;
        for(int i:ids){int v=dist(menus[a],menus[i]);if(v>d){d=v;r=i;}}return r;};
    int a=far(ids[0]),b=far(a);
    vector<pair<int,int>> ranked;
    for(int i:ids)ranked.emplace_back(dist(menus[a],menus[i])-dist(menus[b],menus[i]),i);
    nth_element(ranked.begin(),ranked.begin()+n/2,ranked.end());
    vector<int>x,y;for(int j=0;j<n;j++)(j<n/2?x:y).push_back(ranked[j].second);
    int l=build(x),r=build(y);tree[k].left=l;tree[k].right=r;return k;
}
array<array<vector<int>,512>,3> occ;
vector<L> lifted;
void lift(int k,int parent){
    if(parent>=0)lifted[k]=lifted[parent];
    for(int u=0;u<8;u++){
        U z=tree[k].p[u] & ~(parent<0?U(0):tree[parent].p[u]);
        while(z){int m=64*u+__builtin_ctzll(z);z&=z-1;
            for(int i=0;i<3;i++)for(int h:occ[i][m])
                lifted[k][i][h/64]|=U(1)<<(h%64);
        }
    }
    if(tree[k].left>=0){lift(tree[k].left,k);lift(tree[k].right,k);}
}
vector<array<int,3>> bad;
long long visits=0;
void scan(array<int,3> a){
    ++visits;
    const auto&x=lifted[a[0]][0];const auto&y=lifted[a[1]][1];const auto&z=lifted[a[2]][2];
    for(int j=0;j<W;j++)if(x[j]&y[j]&z[j])return;
    int k=a[0];for(int i:a)if(tree[i].n>tree[k].n)k=i;
    if(tree[k].leaf>=0){
        array<int,3> t;for(int j=0;j<3;j++)t[j]=tree[a[j]].leaf;
        sort(t.begin(),t.end());bad.push_back(t);
        if(bad.size()>=75000){puts("CAP");exit(0);}return;
    }
    vector<int> pos;for(int j=0;j<3;j++)if(a[j]==k)pos.push_back(j);
    for(int s=0;s<=(int)pos.size();s++){
        auto b=a;for(int j=0;j<(int)pos.size();j++)b[pos[j]]=j<s?tree[k].left:tree[k].right;
        scan(b);
    }
}
int main(int argc,char**argv){
    int c=atoi(argv[1]);array<B,512> indicator{};
    for(int w=0;w<512;w++)for(int m=0;m<512;m++){
        int d=0,r=0;bool ok=true;
        for(int j=0;j<9;j++)if((w>>j)&1){
            int o=(m>>j)&1,h=(c>>j)&1;d+=(1-3*o)*(h?-1:1);r|=(o==h);
            if(d>3*r){ok=false;break;}
        }
        if(ok)put(indicator[w],m);
    }
    {
        vector<vector<B>> dp(512);dp[0]={indicator[0]};
        for(int w=1;w<512;w++){
            vector<B> v;
            for(int u=w;u;u&=u-1)for(const B&a:dp[w^(u&-u)])v.push_back(meet(a,indicator[w]));
            dp[w]=minimal(v);
        }
        menus.swap(dp[511]);
    }
    int n=menus.size();
    if(n>16500){puts("SIZECAP");return 0;}
    vector<int> ids(n);for(int i=0;i<n;i++)ids[i]=i;build(ids);
    vector<pair<int,array<int,3>>> histories;
    for(int a=0;a<512;a++)for(int f=511^a,b=f;;b=(b-1)&f){
        array<int,3> h={a,b,f^b};int rank=0;
        for(int m:h){int u=511^(c^m),d=__builtin_popcount(u)+__builtin_popcount(u&c);rank+=d*d;}
        histories.emplace_back(rank,h);if(!b)break;
    }
    sort(histories.begin(),histories.end());
    if(histories.size()!=19683)return 6;
    for(int h=0;h<(int)histories.size();h++)for(int i=0;i<3;i++)occ[i][histories[h].second[i]].push_back(h);
    lifted.resize(tree.size());lift(0,-1);scan({0,0,0});
    sort(bad.begin(),bad.end());if(unique(bad.begin(),bad.end())!=bad.end())return 5;
    set<pair<int,int>> pairs;for(auto a:bad)for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)pairs.emplace(a[i],a[j]);
    FILE*f=fopen(argv[2],"w");if(!f)return 2;
    for(auto p:pairs){
        B z{};for(int a=0;a<512;a++)if(has(menus[p.first],a)){
            int free=511^a;for(int b=free;;b=(b-1)&free){
                if(has(menus[p.second],b))put(z,free^b);if(!b)break;
            }
        }
        fprintf(f,"P %d %d",p.first,p.second);
        for(int m=0;m<512;m++)if(has(z,m)){
            int u=511^(m^c);bool keep=true;
            while(u){int b=u&-u;u^=b;if(has(z,m^b)){keep=false;break;}}
            if(keep)fprintf(f," %d",m);
        }
        fputc('\n',f);
    }
    for(auto a:bad)fprintf(f,"T %d %d %d\n",a[0],a[1],a[2]);
    fclose(f);printf("%d %zu %zu %lld\n",n,bad.size(),pairs.size(),visits);
}
'''

lib=C.CDLL(ctypes.util.find_library("z3") or "libz3.so.4")
P,S=C.c_void_p,C.c_char_p
for name,out,args in [("Z3_mk_config",P,[]),("Z3_del_config",None,[P]),("Z3_mk_context",P,[P]),
                      ("Z3_del_context",None,[P]),("Z3_eval_smtlib2_string",S,[P,S])]:
    fn=getattr(lib,name);fn.argtypes=args;fn.restype=out

def op(s,x,empty):
    x=list(x)
    return empty if not x else x[0] if len(x)==1 else f"({s} {' '.join(x)})"

def solve(c,path,seconds):
    pairs={};ts=[]
    for line in path.read_text().splitlines():
        p,*tail=line.split();a=tuple(map(int,tail))
        if p=="P":pairs[a[:2]]=frozenset(a[2:])
        else:
            i,j,k=a;ts.append(frozenset((pairs[i,j],pairs[i,k],pairs[j,k])))
    if not ts:return 0,Counter(),[]
    cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg);lib.Z3_del_config(cfg)
    def ev(s):
        v=lib.Z3_eval_smtlib2_string(ctx,s.encode()).decode().strip()
        if "(error " in v:raise RuntimeError(v[:600])
        return v
    try:
        ev("(set-option :produce-unsat-cores true)\n(set-logic QF_LRA)\n"+"\n".join(
            f"(declare-const x{j} Real)\n(assert (>= x{j} 0))" for j in range(9)))
        used=set(itertools.chain.from_iterable(pairs.values()));pref={};defs=[]
        for m in sorted(used):
            terms=[]
            for t in range(1,10):
                if ((m^c)>>(t-1))&1:continue
                k=(t,m%(1<<t))
                if k not in pref:
                    a=[(1-3*((m>>j)&1))*(-1 if c>>j&1 else 1) for j in range(t)]
                    el=[j for j,z in enumerate(a) if z>0]
                    if sum(a[j] for j in el)<=3:pref[k]=None
                    else:
                        name=f"p{t}_{k[1]}";pref[k]=name;d=f"d{t}_{k[1]}"
                        terms1=[f"x{j}" if z==1 else f"(- x{j})" if z==-1 else
                                f"(* 2 x{j})" if z==2 else f"(- (* 2 x{j}))" for j,z in enumerate(a)]
                        defs.append(f"(define-fun {d} () Real {op('+',terms1,'0')})")
                        atoms=[f"(> {d} 0)"]+[f"(> {d} (* 3 x{j}))" for j in el]
                        defs.append(f"(define-fun {name} () Bool {op('and',atoms,'true')})")
                if pref[k]:terms.append(pref[k])
            defs.extend([f"(declare-const f{m} Bool)",f"(assert (=> f{m} {op('or',terms,'false')}))"])
        ev("\n".join(defs));known={};deadline=time.monotonic()+seconds
        stats=Counter();core_sizes=[]
        while ts and time.monotonic()<deadline:
            freq=Counter(s for t in ts for s in t if s not in known)
            if not freq:break
            s=max(freq,key=lambda x:(freq[x],len(x),tuple(sorted(x))))
            ms=max(1,min(1000,int(1000*(deadline-time.monotonic()))))
            ev(f"(set-option :timeout {ms})")
            r=ev("(check-sat-assuming ("+" ".join(f"f{m}" for m in sorted(s))+"))")
            assert r in ("unsat","sat","unknown"),r
            known[s]=r;stats[r]+=1
            if r=="unsat":
                text=ev("(get-unsat-core)")
                assert re.fullmatch(r"\(\s*(?:f\d+\s*)*\)",text),text
                core=frozenset(map(int,re.findall(r"f(\d+)",text)))
                assert core and core<=s,(core,s)
                core_sizes.append(len(core))
                ts=[t for t in ts if not any(core<=p for p in t)]
        return len(ts),stats,core_sizes
    finally:lib.Z3_del_context(ctx)

with TemporaryDirectory(prefix="tprop9all-") as tmp:
    w=Path(tmp);src=w/"x.cpp";exe=w/"x";src.write_text(cpp)
    subprocess.run(["c++","-O3","-mpopcnt","-std=c++17",str(src),"-o",str(exe)],check=True)
    # This canonical representative skips low bits 10; swapping arrivals 1
    # and 2 preserves all constraints beyond prefix one, which never fails.
    patterns=[c for c in range(1,511) if c%4!=2]
    assert len(patterns)==382
    stats=Counter();core_hist=Counter();classes=Counter();residual_hist=Counter()
    unresolved={};ledger=[];maxmenus=(0,0);worst=(0,0)
    start=time.monotonic();end=start+272
    for pos,c in enumerate(patterns):
        rem=end-time.monotonic()
        if rem<3:break
        path=w/"res"
        try:
            r=subprocess.run([str(exe),str(c),str(path)],text=True,capture_output=True,
                             timeout=min(20,rem-1),check=True).stdout.strip()
        except subprocess.TimeoutExpired:
            unresolved[c]="timeout";ledger.append((c,"timeout"));continue
        if "CAP" in r:
            unresolved[c]=r;ledger.append((c,r));continue
        n,nt,npairs,nodes=map(int,r.split())
        left,local,cores=solve(c,path,min(4,max(.1,end-time.monotonic())))
        residual_hist[nt]+=1
        stats.update(local);core_hist.update(cores)
        maxmenus=max(maxmenus,(n,c));worst=max(worst,(nt,c))
        classes["OPEN" if left else "LRA" if nt else "CONE"]+=1
        ledger.append((c,n,nt,left))
        if left:unresolved[c]=(nt,left,dict(local))
        if (pos+1)%40==0:
            print("through",c,"processed",pos+1,"classes",dict(classes),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
    print("processed",len(ledger),"/382; next",patterns[len(ledger):len(ledger)+1],
          "last",ledger[-1] if ledger else None)
    print("classes",dict(classes),"residual triples before LRA",sum(k*v for k,v in residual_hist.items()),
          "peak (triple count,mask)",worst,"peak (menu count,mask)",maxmenus)
    print("solver checks",dict(stats),"UNSAT core sizes",dict(sorted(core_hist.items())))
    print("unresolved after attempted checks",unresolved)
    print("SHA256 of repr(ledger)",hashlib.sha256(repr(ledger).encode()).hexdigest())
```
