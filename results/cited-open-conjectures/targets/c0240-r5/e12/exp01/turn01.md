```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

def rot(b, t, n):
    return ((b << t) & ((1 << n) - 1)) | (b >> (n - t))

def orbit(b, n):
    pts = [i for i in range(n) if b >> i & 1]
    return {rot(sum(1 << (u*i % n) for i in pts), t, n)
            for u in range(1, n) if math.gcd(u, n) == 1 for t in range(n)}

def H(b):
    translates = {rot(b, t, 39) for t in range(39)} - {b}
    return sum((Fraction(1, 1 << (c & ~b).bit_count()) for c in translates),
               Fraction())

periodic = []
for p in (3, 13):
    seen = set()
    for a in range(1, 1 << p):
        if a.bit_count() > p//2 or a in seen:
            continue
        seen.update(orbit(a, p))
        b = sum(a << j for j in range(0, 39, p))
        if H(b) > Fraction(2, 3):
            periodic.append(b)

# Four mixed columns, seven points: either four singles and one full
# column, or three doubles and a single. Quotient first by AGL(1,13).
seen_proj = set()
exceptional = set()
profile_hits = 0
for P in itertools.combinations(range(13), 4):
    pm = sum(1 << i for i in P)
    if pm in seen_proj:
        continue
    seen_proj.update(orbit(pm, 13))
    for single in (-1, 0, 1, 2, 3):
        kinds = [1 if single == -1 or j == single else 3 for j in range(4)]
        fulls = set(range(13)) - set(P) if single == -1 else [None]
        for phases in itertools.product(range(3), repeat=3):
            b0 = 0
            for i, kind, z in zip(P, kinds, (0,) + phases):
                q = rot(kind, z, 3)
                b0 |= sum(1 << (i + 13*h) for h in range(3) if q >> h & 1)
            for f in fulls:
                b = b0 if f is None else b0 | sum(1 << (f+13*h) for h in range(3))
                assert b.bit_count() == 7 and (rot(b,13,39) & ~b).bit_count() == 4
                if all((rot(b,t,39) & ~b).bit_count() == 6
                       for t in range(1,20) if t != 13):
                    profile_hits += 1
                    exceptional.add(min(orbit(b,39)))
assert len(seen_proj) == math.comb(13,4)
print("Periodic high-H classes by small-side size:",
      sorted(Counter(b.bit_count() for b in periodic).items()))
print("Exceptional profile: normalized hits, affine classes, masks:",
      profile_hits, len(exceptional), sorted(exceptional), flush=True)

compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    # Still certify the two completed branches if a native compiler is unavailable.
    import random
    def small_basis(b,n):
        k = b.bit_count()
        edges = sorted({rot(b,t,n) for t in range(n)})
        rng = random.Random(b)
        for _ in range(2000):
            labels = [0]*n
            spaces = [{0} for e in edges]
            order = list(range(n))
            rng.shuffle(order)
            for i in order:
                touched = [j for j,e in enumerate(edges) if e >> i & 1]
                avail = set(range(1,1 << k)).difference(*(spaces[j] for j in touched))
                if not avail:
                    break
                x = labels[i] = rng.choice(sorted(avail))
                for j in touched:
                    spaces[j].update([z ^ x for z in spaces[j]])
            else:
                assert all(len(s) == 1 << k for s in spaces)
                return labels
        raise RuntimeError(("unresolved",b,n))
    for b in periodic + sorted(exceptional):
        p = next(t for t in (3,13,39) if rot(b,t,39) == b)
        a = b & ((1 << p)-1)
        cols = small_basis(a,p)
        labels = [cols[i % p] << ((i//p)*a.bit_count()) for i in range(39)]
        for t in range(39):
            piv = {}
            for i in range(39):
                if rot(b,t,39) >> i & 1:
                    x = labels[i]
                    while x and x.bit_length() in piv:
                        x ^= piv[x.bit_length()]
                    assert x
                    piv[x.bit_length()] = x
            assert len(piv) == b.bit_count()
        print("basis", b, H(b), "period", p, "base columns", cols)
    print("Native compiler unavailable; unit, gcd-3 and <=3 mixed-column branches pending.")
else:
    src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
using U=uint32_t;
const M ALL=(M(1)<<39)-1;
const int DEN=1<<19;
int pc(M m){return __builtin_popcountll(m);}
int hi(M m){return 63-__builtin_clzll(m);}
int lo(M m){return __builtin_ctzll(m);}
M rot(M m,int t){return ((m<<t)&ALL)|(m>>(39-t));}
int r13(int m,int t){return ((m<<t)&8191)|(m>>(13-t));}
M choose(int n,int k){M r=1;for(int i=1;i<=k;i++)r=r*(n+1-i)/i;return r;}
int period(M m){return !m?1:rot(m,13)==m?13:rot(m,3)==m?3:39;}
int hnum(M m,int p){
    int h=0;
    for(int t=1;t<=p/2;t++) h+=1<<(19-pc(rot(m,t)&~m));
    return 2*h;
}
M neck(M m){M v=m;for(int t=1;t<39;t++)v=min(v,rot(m,t));return v;}
unordered_set<M> seen;
struct Item {M m;int stage;};
vector<Item> items;
int added[5]={};
void accept(M m,int stage){
    if(pc(m)>19)m^=ALL;
    int p=period(m);
    if((stage!=0 && p<39) || 3*hnum(m,p)<=2*DEN)return;
    M z=neck(m);
    if(seen.count(z))return;
    M canon=z;
    for(int u=1;u<39;u++)if(u%3 && u%13){
        M v=0;
        for(M s=m;s;s&=s-1)v|=M(1)<<((lo(s)*u)%39);
        v=neck(v);seen.insert(v);canon=min(canon,v);
    }
    items.push_back({canon,stage});added[stage]++;
}
M cnt1[6]={},cnt3[6]={};
int gaps[10];
void gapgen(int e,int i,int per,int left,M m){
    if(i==e){
        if(left || e%per)return;
        cnt1[e/2]+=2*(39/(e/per));
        accept(m,1);return;
    }
    int lim=gaps[i-per], remain=e-i-1;
    for(int v=max(1,left-remain*gaps[0]);v<=min(lim,left-remain);v++){
        gaps[i]=v;
        M add=(i%2)?0:((M(1)<<v)-1)<<(39-left);
        gapgen(e,i+1,v==lim?per:i+1,left-v,m|add);
    }
}
struct Row{int id,d,k,n;M mask[3][13]={};};
void branch3(){
    vector<Row> rows;
    for(int a=0;a<8192;a++){
        bool least=true;
        for(int t=1;t<13;t++)if(r13(a,t)<a){least=false;break;}
        if(!least)continue;
        Row s{};
        s.n=(a && a!=8191)?13:1;
        s.id=a+(s.n==13?8192:0);s.k=pc(a);s.d=pc(a&~r13(a,1));
        for(int r=0;r<3;r++)for(int t=0;t<s.n;t++)for(int i=0;i<13;i++)
            if((a>>i)&1)s.mask[r][t]|=M(1)<<((3*(i+t)+13*r)%39);
        rows.push_back(s);
    }
    sort(rows.begin(),rows.end(),[](auto &a,auto &b){return a.d<b.d;});
    for(auto &a:rows)for(auto &b:rows){
        if(a.d+b.d>5)break;
        if(a.id<b.id)continue;
        for(auto &c:rows){
            int d=a.d+b.d+c.d;
            if(d>5)break;
            array<int,3> abc={a.id,b.id,c.id},bca={b.id,c.id,a.id},cab={c.id,a.id,b.id};
            if(abc<bca || abc<cab)continue;
            cnt3[d]+=M(a.n)*b.n*c.n*(abc==bca?1:3);
            if(!d || a.k+b.k+c.k>19)continue;
            for(int j=0;j<b.n;j++)for(int l=0;l<c.n;l++)
                accept(a.mask[0][0]|b.mask[1][j]|c.mask[2][l],2);
        }
    }
    for(int j=0;j<=5;j++){
        M expect=0;
        for(int a=0;a<=j;a++)for(int b=0;b<=j-a;b++)
            expect+=8*choose(13,2*a)*choose(13,2*b)*choose(13,2*(j-a-b));
        assert(cnt3[j]==expect);
    }
}
void branch13(){
    bool used[8192]={};
    M full[8192]={};
    for(int i=1;i<8192;i++){
        int x=lo(i); full[i]=full[i&(i-1)]|((1ULL|(1ULL<<13)|(1ULL<<26))<<x);
    }
    for(int pm=1;pm<8192;pm++){
        int q=pc(pm);
        if(q>3 || used[pm])continue;
        for(int u=1;u<13;u++){
            int v=0;
            for(int s=pm;s;s&=s-1)v|=1<<((u*lo(s))%13);
            for(int t=0;t<13;t++)used[r13(v,t)]=true;
        }
        vector<int> xs;
        for(int s=pm;s;s&=s-1)xs.push_back(lo(s));
        function<void(int,M,int)> visit=[&](int i,M m,int w){
            if(i==q){
                for(int s=8191^pm;;s=(s-1)&(8191^pm)){
                    if(w+3*pc(s)<=19)accept(m|full[s],3);
                    if(!s)break;
                }
                return;
            }
            for(int z=1;z<=6;z++){
                if(i==0 && z!=1 && z!=3)continue;
                M v=0;
                for(int a=0;a<3;a++)if((z>>a)&1)v|=1ULL<<(xs[i]+13*a);
                visit(i+1,m|v,w+pc(z));
            }
        };
        visit(0,0,0);
    }
}
bool independent(M m,const M *labels){
    M piv[39]={};
    for(;m;m&=m-1){
        M x=labels[lo(m)];
        while(x && piv[hi(x)])x^=piv[hi(x)];
        if(!x)return false;
        piv[hi(x)]=x;
    }
    return true;
}
struct Search{
    M b,tr[39],col[39]={};
    int k,p,deg[39]={},edge[39][39];
    mt19937_64 rng;
    Search(M m):b(m),k(pc(m)),p(period(m)),rng(m){
        for(int t=0;t<39;t++){
            tr[t]=rot(m,t);
            if(t<p)for(M s=tr[t];s;s&=s-1){int i=lo(s);edge[i][deg[i]++]=t;}
        }
    }
    bool equiv13(){
        if(k>3 && (k<12 || k>15))return false;
        for(int rep=0;rep<96;rep++){
            for(int r=0;r<3;r++){
                M x=rng()&((1u<<k)-1);
                for(int i=0;i<13;i++){
                    col[(13*r+3*i)%39]=x;
                    if(k>=12)x=(x&~4095ULL)|(((x<<1)&4095)^((x&2048)?4095:0));
                }
            }
            if(independent(tr[0],col)&&independent(tr[13],col)&&independent(tr[26],col))return true;
        }
        return false;
    }
    bool equiv3(){
        for(int rep=0;rep<24;rep++){
            int a=rep%3==0?k/2:rep%3==1?(k+1)/3:rng()%(1+k/2);
            M ev=0;for(int j=0;j<a;j++)ev|=1ULL<<(2*j);
            M od=ev<<1;
            for(int i=0;i<13;i++){
                M x=rng()&((1u<<k)-1);
                for(int z=0;z<3;z++){
                    col[i+13*z]=x;
                    x=(x&~(ev|od))|((x&od)>>1)|(((x&ev)<<1)^(x&od));
                }
            }
            bool ok=true;
            for(int t=0;t<13 && ok;t++)ok=independent(tr[t],col);
            if(ok)return true;
        }
        return false;
    }
    bool greedy(){
        U ker[39][19];int dim[39]={},order[39],n=0;
        U rhs=1u<<k,mask=rhs-1;
        int j=0;
        for(int i=0;i<39;i++)if((b>>i)&1){
            col[i]=1u<<j++;
            for(int t=0;t<p;t++)if(!((tr[t]>>i)&1))ker[t][dim[t]++]=col[i];
        }else order[n++]=i;
        shuffle(order,order+n,rng);
        for(int g=0;g<n;g++){
            int i=order[g],d=deg[i];
            U eq[19]={},freebits=mask;
            for(int e=0;e<d;e++){
                int t=edge[i][e];assert(dim[t]>0);
                if(dim[t]!=1)continue;
                U z=ker[t][0]|rhs;
                while(z&mask){
                    int h=hi(z&mask);
                    if(!eq[h]){eq[h]=z;freebits^=1u<<h;break;}
                    z^=eq[h];
                }
                if(z==rhs)return false;
            }
            int nf=pc(freebits),limit=nf<=5?1<<nf:48;
            U start=rng()&freebits,s=0,x=0;
            bool ok=false;int hit[39];
            for(int trial=0;trial<limit && !ok;trial++){
                x=nf<=5?(s^start):(U(rng())&freebits);
                s=(s-freebits)&freebits;
                for(U h=mask^freebits;h;h&=h-1){
                    int l=lo(h);
                    if(__builtin_parity(eq[l]&x)!=bool(eq[l]&rhs))x|=1u<<l;
                }
                ok=true;
                for(int e=0;e<d;e++){
                    int t=edge[i][e],h=0;
                    while(h<dim[t] && !__builtin_parity(ker[t][h]&x))h++;
                    if(h==dim[t]){ok=false;break;}
                    hit[e]=h;
                }
            }
            if(!ok)return false;
            col[i]=x;
            for(int e=0;e<d;e++){
                int t=edge[i][e],h=hit[e];
                U v=ker[t][h];ker[t][h]=ker[t][--dim[t]];
                for(int u=0;u<dim[t];u++)if(__builtin_parity(ker[t][u]&x))ker[t][u]^=v;
            }
        }
        return true;
    }
    void verify(){
        M piv[19]={},word[19]={},dual[39]={};
        int r=0;
        for(int i=0;i<39;i++){
            assert(col[i]<(1ULL<<k));
            M x=col[i],v=1ULL<<i;
            while(x && piv[hi(x)]){int j=hi(x);x^=piv[j];v^=word[j];}
            if(x){piv[hi(x)]=x;word[hi(x)]=v;}
            else {for(;v;v&=v-1)dual[lo(v)]|=1ULL<<r;r++;}
        }
        assert(r==39-k);
        for(int t=0;t<39;t++){
            assert(independent(tr[t],col));
            assert(independent(ALL^tr[t],dual));
        }
    }
};
int main(){
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    int n0,n4;cin>>n0>>n4;vector<M> rare(n4);
    for(int i=0;i<n0;i++){M m;cin>>m;accept(m,0);}
    for(M &m:rare)cin>>m;
    for(int j=1;j<=5;j++){
        int e=2*j;
        for(int v=(39+e-1)/e;v<=40-e;v++){
            gaps[0]=v;gapgen(e,1,1,39-v,(1ULL<<v)-1);
        }
        assert(cnt1[j]==2*choose(39,e));
    }
    cout<<"Unit-shift labelled counts by d=1..5:";
    for(int j=1;j<=5;j++)cout<<" "<<cnt1[j];cout<<endl;
    branch3();cout<<"Shift-3 labelled counts by d=0..5:";
    for(M c:cnt3)cout<<" "<<c;cout<<endl;
    branch13();
    for(M m:rare)accept(m,4);
    assert(added[0]==n0 && added[4]==n4);
    cout<<"New high-H affine/complement classes (periodic, unit, gcd3, mixed<=3, exceptional):";
    for(int a:added)cout<<" "<<a;cout<<"; total "<<items.size()<<" in "<<elapsed()<<"s"<<endl;
    sort(items.begin(),items.end(),[](auto a,auto b){return a.m<b.m;});
    int sizes[20]={},method[3]={},checked=0,mxtries=0,skipped=0;
    M sample[2]={},labels[2][39]={};int sh[2]={},sk[2]={};
    vector<M> failed;
    for(auto item:items){
        Search s(item.m);sizes[s.k]++;
        if(elapsed()>265){skipped++;continue;}
        int which=0,tries=0;
        if(!s.equiv3()){
            which=1;
            if(!s.equiv13()){
                which=2;bool ok=false;
                while(tries<384 && !ok){tries++;ok=s.greedy();}
                if(!ok){failed.push_back(item.m);continue;}
            }
        }
        s.verify();method[which]++;checked++;mxtries=max(mxtries,tries);
        int h=hnum(s.b,s.p);
        for(int j=0;j<2;j++)if(!sample[j] ||
            (j==0 ? (s.k>sk[j] || (s.k==sk[j] && h<sh[j])) :
                    (item.stage==4 && s.b<sample[j]) || h<sh[j])){
            sample[j]=s.b;sh[j]=h;sk[j]=s.k;copy(s.col,s.col+39,labels[j]);
        }
    }
    cout<<"High-H classes by k:";
    for(int i=1;i<=19;i++)cout<<" "<<i<<":"<<sizes[i];cout<<endl;
    cout<<"Certified order3/order13/unrestricted: "<<method[0]<<" "<<method[1]<<" "<<method[2]
        <<"; checked "<<39LL*checked<<" primal and "<<39LL*checked
        <<" dual translate ranks; max greedy tries "<<mxtries<<endl;
    cout<<"Failed searches "<<failed.size()<<"; not tried due to time "<<skipped<<endl;
    for(int i=0;i<(int)failed.size() && i<100;i++)cout<<"unresolved "<<failed[i]<<endl;
    for(int j=0;j<2;j++)if(sample[j]){
        cout<<"Example mask "<<sample[j]<<" k "<<sk[j]<<" H "<<sh[j]<<"/"<<DEN<<" columns:";
        for(M x:labels[j])cout<<" "<<x;cout<<endl;
    }
}
'''
    data = [len(periodic), len(exceptional), *periodic, *sorted(exceptional)]
    with tempfile.TemporaryDirectory(prefix="basis39-") as tmp:
        cpp = Path(tmp, "basis.cpp")
        exe = Path(tmp, "basis")
        cpp.write_text(src)
        subprocess.run([compiler, "-std=c++17", "-O3", "-march=native",
                        os.fspath(cpp), "-o", os.fspath(exe)], check=True)
        subprocess.run([os.fspath(exe)], input=" ".join(map(str, data))+"\n",
                       text=True, check=True, timeout=278)
```
