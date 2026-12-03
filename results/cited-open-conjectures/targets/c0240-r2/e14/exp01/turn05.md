```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, hashlib, shutil, subprocess, zlib

packed = r"""c-l2kze^)Q7-d}{4+M9?0|!~WG+ue6u~STWrGJsmI<vRC#pV_kiGsI88@t0oFoIzGfp*$lEjC9A#UwhAl^ZjDNwgW>@V)na@4c?z)5r{06BT3DD>c6nR9T@r+ZM}t*Jhj^{M*?5KY^f?`t#u27z@#5D!+mc%sRM*ObB6th+LZzQa<R9e>5V3uir|axN#N?96X(Ei3<9!JIZ52t<65Qn<DqCD2zkXM0wE05Y9v<Y;*;&B5iCW;*Vc0`$_L;0p|JXdafLX;ZNJ;e9avg%eCA<`w}CZ9@LMQk!6{fL2#JIF7)r>?K^mj?8v=n!x=`R7*%wdHT4ByxF6aS;+|r5%_xtdJo;Cnr^Y6w5LAbHRB{pVUVaKjd(Iu!DH6p{CoiS3QbtnS@c-6MzJ2s&_Mb0i5$}))vJqVjk5e;40}tD^-W;jxq*kE{ClPPur$5kcUiCa8r!9wyq4e$M?Ta_sxAKuFN~40VX(563>&=VD0+Gk7BfLcKU4IGh_h0IO"""
raw = zlib.decompress(base64.b85decode(packed))
assert hashlib.sha256(raw).hexdigest() == "72553083008923664255c7ef182efb0cd9125b02b7a9772eaf2eea816df2d40e"
def varints(buf):
    x = s = 0
    for v in buf:
        x |= (v & 127) << s
        if v < 128:
            yield x
            x = s = 0
        else:
            s += 7
    assert s == 0

it = iter(varints(raw))
records = []
for b, count in zip(range(8,26), [5,8,13,7,6,7,8,11,11,3,3,0,0,5,2,1,0,1]):
    B = 0
    for _ in range(count):
        B += next(it)
        rs = next(it)
        assert B.bit_count() == b and rs
        records.append((B,rs))
assert next(it,None) is None and len(records) == 91

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
U bit(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
U rot(U x,int s,int p){return ((x<<s)&(bit(p)-1))|(x>>(p-s));}
U canon(U x,int p){
    U a=x;
    for(U q=x;q;q&=q-1)a=min(a,rot(x,p-lo(q),p));
    return a;
}

struct Graph{
    U adj[35]={};
    int L=0,omega=0;
    void expand(U cand,int depth,int &best) const{
        if(!cand){best=max(best,depth);return;}
        if(depth+pc(cand)<=best)return;
        int idx[35],colors[35],n=0,k=0;
        U rem=cand;
        while(rem){
            ++k;
            for(U q=rem;q;){
                int v=lo(q);U a=bit(v);
                idx[n]=v;colors[n++]=k;
                rem^=a;q=(q^a)&~adj[v];
            }
        }
        for(int i=n-1;i>=0;i--){
            if(depth+colors[i]<=best)return;
            int v=idx[i];
            expand(cand&adj[v],depth+1,best);
            cand^=bit(v);
        }
    }
    int clique(U cand) const{
        if(!cand||omega==L)return pc(cand);
        int lb=0;
        for(U q=cand;q;){int v=lo(q);++lb;q&=adj[v];}
        if(lb<min(omega,pc(cand)))expand(cand,0,lb);
        return lb;
    }
};
map<U,Graph> graphs;
Graph* graph(int L,U nbors){
    U key=bit(L)|nbors;
    auto [it,ins]=graphs.try_emplace(key);
    Graph &g=it->second;
    if(ins){
        g.L=L;
        for(int t=0;t<L;t++)g.adj[t]=rot(nbors,t,L);
        int best=1;
        g.expand(nbors,1,best); // every translate can be moved to vertex 0
        g.omega=best;
        assert(best>=1&&best<=L);
    }
    return &g;
}

struct Orb{
    U M,w,hit[35]={};
    int h,L;
    Graph *g;
};
struct Row{int classes=0,pairs=0,global=0,cap=0,induced=0,surv=0;};
Row rows[36];
int main(){
    U B,rs;
    while(cin>>B>>rs){
        int b=pc(B);Row &row=rows[b];row.classes++;
        U C=(bit(35)-1)^B,S=bit(35-b);
        int p=1;while(rot(C,p,35)!=C)p++;
        U pt[35]={};
        for(int t=0;t<p;t++)for(U q=rot(C,t,35);q;q&=q-1)pt[lo(q)]|=bit(t);
        unordered_map<U,U> dp{{bit(p)-1,1}};
        for(U q=C;q;q&=q-1){
            auto next=dp;
            for(auto [M,w]:dp)next[M&pt[lo(q)]]+=w;
            dp.swap(next);
        }
        vector<Orb> os;
        U check=0;
        for(auto [M,w]:dp){
            assert(M&1);
            if(canon(M,p)!=M)continue;
            Orb o{};o.M=M;o.w=w;o.h=pc(M);
            int L=1;while(rot(M,L,p)!=M)L++;
            o.L=L;
            U nbors=0;
            for(int t=0;t<L;t++){
                U X=rot(M,t,p);
                if(t&&(X&M))nbors|=bit(t);
                for(U q=X;q;q&=q-1)o.hit[lo(q)]|=bit(t);
            }
            o.g=graph(L,nbors);
            assert(pc(o.hit[0])*p==L*o.h);
            assert(o.g->omega>=pc(o.hit[0]));
            check+=w*pc(o.hit[0]);
            os.push_back(o);
        }
        assert(check==S);
        sort(os.begin(),os.end(),[](const Orb&a,const Orb&b){return a.w*a.L>b.w*b.L;});
        U remain=0;
        for(U qr=rs;qr;qr&=qr-1){
            int r=lo(qr);row.pairs++;
            U global=0;
            for(auto &o:os)if(o.h>=r)global+=o.w*o.g->omega;
            if(global<=S)continue;
            row.global++;
            bool cap=false,ind=false;
            for(const Orb &anchor:os){
                if(anchor.h!=r)continue;
                U A=anchor.M,ub=global;
                vector<pair<const Orb*,U>> refine;
                for(auto &o:os)if(o.h>=r){
                    U allow=0;
                    for(U q=A;q;q&=q-1)allow|=o.hit[lo(q)];
                    int k=min(o.g->omega,pc(allow));
                    ub-=o.w*(o.g->omega-k);
                    if(ub<=S)break;
                    if(k>1 && o.g->omega<o.L && pc(allow)<o.L)
                        refine.push_back({&o,allow});
                }
                if(ub<=S)continue;
                cap=true;
                for(auto [o,allow]:refine){
                    int k=min(o->g->omega,pc(allow));
                    int exact=o->g->clique(allow);
                    assert(exact<=k);
                    ub-=o->w*(k-exact);
                    if(ub<=S)break;
                }
                if(ub>S){ind=true;break;}
            }
            row.cap+=cap;row.induced+=ind;
            if(ind)remain|=bit(r);
        }
        if(remain){
            row.surv++;
            cout<<"KEEP "<<b<<" "<<B<<" "<<remain<<endl;
        }
    }
    for(int b=8;b<=25;b++){
        auto v=rows[b];
        printf("ROW %d %d %d %d %d %d %d\n",b,v.classes,v.pairs,v.global,v.cap,v.induced,v.surv);
    }
    printf("Distinct orbit intersection graphs: %zu\n",graphs.size());
}
'''
with TemporaryDirectory(dir=".") as tmp:
    exe = Path(tmp).resolve()/"orbits"
    cc = next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
    subprocess.run([cc,"-std=c++17","-O3","-march=native","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    print("ROW b input-classes input-(B,r) global-orbit-pass anchor-cap-pass induced-clique-pass remaining-classes",flush=True)
    subprocess.run([str(exe)],input="".join(f"{B} {rs}\n" for B,rs in records),text=True,check=True)
```
