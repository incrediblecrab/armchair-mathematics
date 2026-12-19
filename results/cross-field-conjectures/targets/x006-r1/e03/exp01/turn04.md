```python
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as C, ctypes.util, itertools, subprocess, time

# A tree groups cones by common passing masks. A partition at an internal
# node certifies every triple below it. Only uncovered leaves need LRA cuts.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <tuple>
#include <set>
using namespace std;
using U=uint64_t;
using B=array<U,8>;
const int WORDS=(19683+63)/64;
using L=array<array<U,WORDS>,3>;
int c;
bool has(const B&a,int m){return (a[m/64]>>(m%64))&1;}
void put(B&a,int m){a[m/64]|=U(1)<<(m%64);}
B both(const B&a,const B&b){B z;for(int k=0;k<8;k++)z[k]=a[k]&b[k];return z;}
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
    for(int i:ids)p=both(p,menus[i]);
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
    for(int j=0;j<WORDS;j++)if(x[j]&y[j]&z[j])return;
    int k=a[0];for(int i:a)if(tree[i].n>tree[k].n)k=i;
    if(tree[k].leaf>=0){
        array<int,3> t;for(int j=0;j<3;j++)t[j]=tree[a[j]].leaf;
        sort(t.begin(),t.end());bad.push_back(t);
        if(bad.size()>=75000){puts("RESIDUAL CAP");fflush(stdout);exit(0);}
        return;
    }
    vector<int> pos;for(int j=0;j<3;j++)if(a[j]==k)pos.push_back(j);
    for(int s=0;s<=(int)pos.size();s++){
        auto b=a;for(int j=0;j<(int)pos.size();j++)b[pos[j]]=j<s?tree[k].left:tree[k].right;
        scan(b);
    }
}
int main(int argc,char**argv){
    c=atoi(argv[1]);
    array<B,512> indicator{};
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
            for(int u=w;u;u&=u-1)for(const B&a:dp[w^(u&-u)])v.push_back(both(a,indicator[w]));
            dp[w]=minimal(v);
        }
        menus.swap(dp[511]);
    }
    int n=menus.size();printf("menus=%d ",n);fflush(stdout);
    if(n>16500){puts("SIZE CAP");return 0;}
    vector<int> ids(n);for(int i=0;i<n;i++)ids[i]=i;build(ids);
    vector<pair<int,array<int,3>>> histories;
    for(int a=0;a<512;a++)for(int f=511^a,b=f;;b=(b-1)&f){
        array<int,3> h={a,b,f^b};int rank=0;
        for(int m:h){int u=511^(c^m),d=__builtin_popcount(u)+__builtin_popcount(u&c);rank+=d*d;}
        histories.emplace_back(rank,h);if(!b)break;
    }
    sort(histories.begin(),histories.end());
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
    fclose(f);printf("tree_tests=%lld residual=%zu pairs=%zu\n",visits,bad.size(),pairs.size());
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

def exact(c,path,seconds):
    pairs={};ts=[]
    for line in path.read_text().splitlines():
        p,*tail=line.split();a=tuple(map(int,tail))
        if p=="P":pairs[a[:2]]=a[2:]
        else:
            i,j,k=a;ts.append(frozenset((pairs[i,j],pairs[i,k],pairs[j,k])))
    if not ts:return "EXCLUDED without LRA"
    cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg);lib.Z3_del_config(cfg)
    def ev(s):
        v=lib.Z3_eval_smtlib2_string(ctx,s.encode()).decode().strip()
        if "(error " in v:raise RuntimeError(v[:600])
        return v
    try:
        ev("(set-logic QF_LRA)\n"+"\n".join(f"(declare-const x{j} Real)\n(assert (>= x{j} 0))" for j in range(9)))
        used=set(itertools.chain.from_iterable(pairs.values()));pref={};defs=[]
        for m in sorted(used):
            terms=[]
            for t in range(1,10):
                if ((m^c)>>(t-1))&1:continue
                k=(t,m%(1<<t))
                if k not in pref:
                    a=[(1-3*((m>>j)&1))*(-1 if c>>j&1 else 1) for j in range(t)]
                    el=[j for j in range(t) if a[j]>0]
                    if sum(a[j] for j in el)<=3:pref[k]=None
                    else:
                        name=f"p{t}_{k[1]}";pref[k]=name
                        d=f"d{t}_{k[1]}"
                        terms1=[f"x{j}" if z==1 else f"(- x{j})" if z==-1 else
                                f"(* 2 x{j})" if z==2 else f"(- (* 2 x{j}))" for j,z in enumerate(a)]
                        defs.append(f"(define-fun {d} () Real {op('+',terms1,'0')})")
                        atoms=[f"(> {d} 0)"]+[f"(> {d} (* 3 x{j}))" for j in el]
                        defs.append(f"(define-fun {name} () Bool {op('and',atoms,'true')})")
                if pref[k]:terms.append(pref[k])
            defs.append(f"(define-fun f{m} () Bool {op('or',terms,'false')})")
        ev("\n".join(defs));known={};deadline=time.monotonic()+seconds
        while ts and time.monotonic()<deadline:
            freq={}
            for t in ts:
                for s in t:
                    if s not in known:freq[s]=freq.get(s,0)+1
            if not freq:break
            s=max(freq,key=lambda x:(freq[x],len(x)))
            ms=max(1,min(2500,int(1000*(deadline-time.monotonic()))))
            ev(f"(set-option :timeout {ms})\n(push)")
            r=ev(f"(assert {op('and',(f'f{m}' for m in s),'true')})\n(check-sat)")
            ev("(pop)");known[s]=r
            if r=="unsat":ts=[t for t in ts if s not in t]
        return ("EXCLUDED" if not ts else "OPEN",len(ts),
                {r:list(known.values()).count(r) for r in ("unsat","sat","unknown")})
    finally:lib.Z3_del_context(ctx)

with TemporaryDirectory(prefix="tp-tree-") as tmp:
    w=Path(tmp);src=w/"x.cpp";exe=w/"x";src.write_text(cpp)
    subprocess.run(["c++","-O3","-mpopcnt","-std=c++17",str(src),"-o",str(exe)],check=True)
    end=time.monotonic()+273
    # Finish the two exceptional extensions, cross-check a previous count,
    # then probe other nine-item sign patterns within the very same hypothesis.
    for c in (247,251,447,127,253,239,223,191+128,319,351,375,379,381,478,374,170,341,85,42,21,5):
        rem=end-time.monotonic()
        if rem<6:break
        path=w/f"out{c}";t=time.monotonic()
        try:
            r=subprocess.run([str(exe),str(c),str(path)],text=True,capture_output=True,
                             timeout=min(45,rem-2),check=True)
        except subprocess.TimeoutExpired as e:
            print(c,"TIMEOUT",e.stdout,flush=True);continue
        print(c,r.stdout.strip(),exact(c,path,min(15,max(1,end-time.monotonic()))) if path.exists() else "",
              "seconds",round(time.monotonic()-t,2),flush=True)
```
