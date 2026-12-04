```python
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as C
import ctypes.util
import itertools
import subprocess
import time

# Self-contained: no files from an earlier sandbox run are needed.
# Conditional history cuts: if two rows pass every mask in menus A and B,
# then a counterexample's third row must fail EVERY complementary mask.
# These are nine-item masks: failure may be early or at the ninth arrival.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using B=array<uint64_t,8>;
bool has(const B&a,int m){return (a[m/64]>>(m%64))&1;}
void put(B&a,int m){a[m/64]|=uint64_t(1)<<(m%64);}
bool sub(const B&a,const B&b){
    for(int k=0;k<8;k++) if(a[k]&~b[k])return false;
    return true;
}
bool meet(const B&a,const B&b){
    for(int k=0;k<8;k++) if(a[k]&b[k])return true;
    return false;
}
int card(const B&a){int n=0;for(auto u:a)n+=__builtin_popcountll(u);return n;}
vector<B> minimal(vector<B>& v){
    sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
    vector<pair<int,int>> q;
    for(int i=0;i<(int)v.size();i++)q.emplace_back(card(v[i]),i);
    sort(q.begin(),q.end()); vector<B> r;
    for(auto x:q){
        const B& b=v[x.second];bool drop=false;
        for(const B&a:r)if(sub(a,b)){drop=true;break;}
        if(!drop)r.push_back(b);
    }
    return r;
}
int main(int argc,char**argv){
    int c=atoi(argv[1]);
    array<B,512> indicator{};
    for(int w=0;w<512;w++)for(int m=0;m<512;m++){
        int d=0,r=0;bool ok=true;
        for(int j=0;j<9;j++)if(w>>j&1){
            int o=m>>j&1,h=c>>j&1;
            d+=(1-3*o)*(h?-1:1);
            r|=(o==h);
            if(d>3*r){ok=false;break;}
        }
        if(ok)put(indicator[w],m);
    }
    // A row on an order cone is a nonnegative sum of its nested indicators.
    // For a fixed mask/prefix the same highest eligible item realizes R on
    // all generators. Thus the intersection passes on the entire cone.
    vector<vector<B>> dp(512);dp[0]={indicator[0]};
    for(int w=1;w<512;w++){
        vector<B> v;
        for(int u=w;u;u&=u-1)for(const B&a:dp[w^(u&-u)]){
            B b;for(int k=0;k<8;k++)b[k]=a[k]&indicator[w][k];v.push_back(b);
        }
        dp[w]=minimal(v);
    }
    const auto& menus=dp[511];int n=menus.size();
    printf("menus %d\n",n);fflush(stdout);
    vector<vector<int>> masks(n);
    B common=menus[0];
    for(int i=0;i<n;i++){
        for(int m=0;m<512;m++)if(has(menus[i],m))masks[i].push_back(m);
        for(int k=0;k<8;k++)common[k]&=menus[i][k];
    }
    FILE*f=fopen(argv[2],"w");if(!f)return 2;
    long long triples=0,pairs=0;
    for(int i=0;i<n;i++){
        array<B,512> bysecond{};
        for(int a:masks[i]){
            int free=511^a;
            for(int b=free;;b=(b-1)&free){
                put(bysecond[b],free^b);if(!b)break;
            }
        }
        for(int j=i;j<n;j++){
            B z{};
            for(int b:masks[j])for(int k=0;k<8;k++)z[k]|=bysecond[b][k];
            if(meet(z,common))continue;
            bool recorded=false;
            for(int l=0;l<n;l++)if(!meet(z,menus[l])){
                if(!recorded){
                    fprintf(f,"P %d %d",i,j);pairs++;recorded=true;
                    // Favorable bits = m xor c. Giving a row a good or
                    // relieving it of a chore cannot destroy fairness.
                    for(int m=0;m<512;m++)if(has(z,m)){
                        int u=511^(m^c);bool maximal=true;
                        while(u){int b=u&-u;u^=b;if(has(z,m^b)){maximal=false;break;}}
                        if(maximal)fprintf(f," %d",m);
                    }
                    fprintf(f,"\n");
                }
                if(l>=j){
                    fprintf(f,"T %d %d %d\n",i,j,l);triples++;
                    if(triples==250000){fclose(f);puts("truncated");return 0;}
                }
            }
        }
    }
    fclose(f);printf("remaining unordered triples %lld; involved pairs %lld\n",triples,pairs);
}
'''

libname = ctypes.util.find_library("z3")
lib = C.CDLL(libname or "libz3.so.4")
P, S = C.c_void_p, C.c_char_p
for name, rest, args in [
    ("Z3_mk_config",P,[]),("Z3_del_config",None,[P]),("Z3_mk_context",P,[P]),
    ("Z3_del_context",None,[P]),("Z3_eval_smtlib2_string",S,[P,S])
]:
    f=getattr(lib,name)
    f.argtypes,f.restype=args,rest

def op(s,terms,empty):
    terms=list(terms)
    return empty if not terms else terms[0] if len(terms)==1 else f"({s} {' '.join(terms)})"

def row_solver(c, path, budget):
    pairs={}
    triples=[]
    for line in path.read_text().splitlines():
        p,*ns=line.split()
        a=tuple(map(int,ns))
        if p=="P": pairs[a[:2]]=a[2:]
        else: triples.append(a)
    if not triples: return "EXCLUDED: every cone triple already has a partition"
    def constraints(t):
        i,j,k=t
        return frozenset((pairs[i,j],pairs[i,k],pairs[j,k]))
    obligations=list(map(constraints,triples))
    cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg);lib.Z3_del_config(cfg)
    def ev(s):
        r=lib.Z3_eval_smtlib2_string(ctx,s.encode()).decode().strip()
        if "(error " in r: raise RuntimeError(r[:1000])
        return r
    try:
        ev("(set-logic QF_LRA)\n"+"\n".join(
            f"(declare-const x{j} Real)\n(assert (>= x{j} 0))" for j in range(9)))
        used=set(itertools.chain.from_iterable(itertools.chain.from_iterable(obligations)))
        definitions=[]
        prefixes={}
        for m in sorted(used):
            terms=[]
            for t in range(1,10):
                if ((m^c)>>(t-1))&1: continue
                key=(t,m%2**t)
                if key not in prefixes:
                    coeff=[(1-3*((m>>j)&1))*(-1 if c>>j&1 else 1) for j in range(t)]
                    eligible=[j for j,z in enumerate(coeff) if z>0]
                    if sum(coeff[j] for j in eligible)<=3:
                        prefixes[key]=None
                    else:
                        def lin(v):
                            return op("+",(
                                f"x{j}" if a==1 else f"(- x{j})" if a==-1 else
                                f"(* {a} x{j})" if a>0 else f"(- (* {-a} x{j}))"
                                for j,a in enumerate(v) if a), "0")
                        nm=f"p{t}_{key[1]}"
                        # Strict failure: D>0 and D>3x_j for every eligible j.
                        atoms=[f"(> {lin(coeff)} 0)"]
                        for j in eligible:
                            v=coeff.copy();v[j]-=3
                            atoms.append(f"(> {lin(v)} 0)")
                        definitions.append(f"(define-fun {nm} () Bool {op('and',atoms,'true')})")
                        prefixes[key]=nm
                if prefixes[key]: terms.append(prefixes[key])
            definitions.append(f"(define-fun f{m} () Bool {op('or',terms,'false')})")
        ev("\n".join(definitions))
        deadline=time.monotonic()+budget;known={};todo=obligations
        stats={"sat":0,"unsat":0,"unknown":0}
        while todo and time.monotonic()<deadline:
            freq={}
            for o in todo:
                for s in o:
                    if s not in known: freq[s]=freq.get(s,0)+1
            if not freq: break
            s=max(freq,key=lambda a:(freq[a],len(a)))
            ms=max(1,min(2500,int(1000*(deadline-time.monotonic()))))
            ev(f"(set-option :timeout {ms})\n(push)")
            r=ev(f"(assert {op('and',(f'f{m}' for m in s),'true')})\n(check-sat)")
            ev("(pop)")
            stats[r]+=1;known[s]=r
            if r=="unsat": todo=[o for o in todo if s not in o]
        return ("EXCLUDED" if not todo else "UNRESOLVED",
                "triples still possible",len(todo),"of",len(triples),
                "distinct forced sets checked",stats)
    finally:
        lib.Z3_del_context(ctx)

with TemporaryDirectory(prefix="tprop9-") as tmp:
    w=Path(tmp);src=w/"menus.cpp";exe=w/"menus"
    src.write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    for c in (191,447,247,503,251,507):
        print("chore mask",c,flush=True)
        p=w/f"res{c}"
        try:
            r=subprocess.run([str(exe),str(c),str(p)],timeout=23,text=True,
                             capture_output=True,check=True)
        except subprocess.TimeoutExpired as e:
            print("cone enumeration timed out",e.stdout,flush=True);continue
        print(r.stdout.strip(),flush=True)
        if "truncated" not in r.stdout:
            print(row_solver(c,p,18),flush=True)
```
