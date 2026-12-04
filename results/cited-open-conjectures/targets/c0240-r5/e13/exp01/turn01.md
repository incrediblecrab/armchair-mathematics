```python
import hashlib
import math
import pathlib
import shutil
import subprocess
import tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
using V = uint32_t;
using Labels = array<V,43>;

int p, halfp, invk[44];
U full, mul[43][6][256], generated;
unordered_set<U> reps;
int pc(U x) { return __builtin_popcountll(x); }
int bit(U x) { return __builtin_ctzll(x); }
int parity(V x) { return __builtin_parity(x); }
U rot(U x,int t) { return ((x<<t)&full)|(x>>(p-t)); }
void require(bool ok) { if (!ok) { cerr<<"audit failed"<<endl; abort(); } }

U binom(int n,int k) {
    U x=1;
    for(int i=1;i<=k;i++) x=x*(n-i+1)/i;
    return x;
}
U scaledH(U b) {
    U h=0;
    for(int t=1;t<=halfp;t++) h+=U(2)<<pc(b&rot(b,t));
    return h; // 2^k H, using paired shifts
}
U canonical(U b,int k) {
    int s=0;
    for(U x=b;x;x&=x-1) s+=bit(x);
    b=rot(b,(p-(s*invk[k])%p)%p);
    U best=b;
    for(int a=2;a<p;a++) {
        U x=b,y=0;
        for(int j=0;j<6;j++,x>>=8) y|=mul[a][j][x&255];
        best=min(best,y);
    }
    return best;
}
void ingest(U x,bool boundaries) {
    generated++;
    if(boundaries) {
        // Prefix XOR integrates the cyclic transitions; the other solution
        // is the complement. Exactly one has size at most floor(p/2).
        for(int j=1;j<p;j*=2) x^=x<<j;
        x&=full;
        if(pc(x)>halfp) x^=full;
        if(pc(x)<=7) return;
    }
    int k=pc(x);
    if(3*scaledH(x)>(U(2)<<k)) reps.insert(canonical(x,k));
}
// Each nonempty proper m-set has exactly one translate with sum 0 mod p.
// Choose its first m-1 residues, then the last residue is forced.
void enumerate(int lo,int need,int sum,U mask,bool boundaries) {
    if(need==1) {
        int last=(p-sum%p)%p;
        if(last>=lo) ingest(mask|(U(1)<<last),boundaries);
        return;
    }
    for(int i=lo;i<=p-need;i++)
        enumerate(i+1,need-1,sum+i,mask|(U(1)<<i),boundaries);
}

struct RNG {
    U s;
    U next() {
        s+=0x9e3779b97f4a7c15ULL;
        U z=s;
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
};
struct Normals { int n; V a[21]; };
struct Case {
    U b;
    int k,base[21],outside[43],inc[43][21];
    Case(U mask): b(mask),k(pc(mask)) {
        int m=0,n=0;
        for(int i=0;i<p;i++)
            if((b>>i)&1) base[m++]=i; else outside[n++]=i;
        for(int i=0;i<p;i++) for(int j=0;j<k;j++)
            inc[i][j]=(p+i-base[j])%p;
    }
    bool construct(RNG &rng,Labels &col) const {
        Normals ns[43];
        int order[43],d=p-k;
        copy(outside,outside+d,order);
        for(int i=d-1;i>0;i--) swap(order[i],order[rng.next()%(i+1)]);
        for(int i=0;i<k;i++) col[base[i]]=V(1)<<i;
        const V rhs=V(1)<<k, km=rhs-1;
        for(int t=0;t<p;t++) {
            U edge=rot(b,t);
            auto &s=ns[t]; s.n=0;
            for(int j=0;j<k;j++) if(!(edge&(U(1)<<base[j])))
                s.a[s.n++]=V(1)<<j;
        }
        for(int oi=0;oi<d;oi++) {
            int pos=order[oi];
            V piv[21]={}, freebits=km;
            int extra[21],ne=0,hard[21],nh=0;
            for(int j=0;j<k;j++) {
                int t=inc[pos][j];
                const auto &s=ns[t];
                require(s.n>0);
                if(s.n>1) { extra[ne++]=t; continue; }
                hard[nh++]=t;
                // The last column on this translate must satisfy a.v=1.
                V eq=s.a[0]|rhs;
                while(eq&km) {
                    int h=__builtin_ctz(eq&km);
                    if(piv[h]) eq^=piv[h];
                    else { piv[h]=eq; freebits^=V(1)<<h; break; }
                }
                if(eq==rhs) return false;
            }
            int ord[21],no=0;
            for(int i=k-1;i>=0;i--) if(piv[i]) ord[no++]=i;
            int nf=pc(freebits);
            int cap=nf<=8 ? 1<<nf : 384;
            V initial=V(rng.next())&freebits, sub=0;
            bool found=false;
            for(int it=0;it<cap;it++) {
                V v=(nf<=8 ? initial^sub : V(rng.next())&freebits);
                sub=(sub-freebits)&freebits;
                for(int l=0;l<no;l++) {
                    int h=ord[l];
                    v^=V(parity((v|rhs)&piv[h]))<<h;
                }
                if(!v) continue;
                int hit[21],j=0;
                for(;j<ne;j++) {
                    auto &s=ns[extra[j]];
                    int h=0;
                    while(h<s.n && !parity(v&s.a[h])) h++;
                    if(h==s.n) break;
                    hit[j]=h;
                }
                if(j!=ne) continue;
                col[pos]=v; found=true;
                for(int l=0;l<nh;l++) ns[hard[l]].n=0;
                for(int l=0;l<ne;l++) {
                    auto &s=ns[extra[l]];
                    int h=hit[l]; V z=s.a[h];
                    s.a[h]=s.a[--s.n];
                    for(int i=0;i<s.n;i++)
                        if(parity(s.a[i]&v)) s.a[i]^=z;
                }
                break;
            }
            if(!found) return false;
        }
        return true;
    }
};
// Independent verifier: enumerate translated positions directly and eliminate
// the actual columns, without using the search's normal spaces or rotations.
void check_all_ranks(U mask,const array<U,43>& cols,int dim) {
    for(int t=0;t<p;t++) {
        U piv[43]={};
        int r=0;
        for(int j=0;j<p;j++) if(mask&(U(1)<<j)) {
            U x=cols[(j+t)%p];
            require((x>>dim)==0);
            while(x) {
                int h=bit(x);
                if(piv[h]) x^=piv[h];
                else { piv[h]=x; r++; break; }
            }
        }
        require(r==dim);
    }
}
void verify(const Case& c,const Labels& col) {
    array<U,43> primal{},dual{};
    for(int j=0;j<p;j++) primal[j]=col[j];
    for(int i=0;i<c.k;i++) require(primal[c.base[i]]==(U(1)<<i));
    for(int j=0;j<p-c.k;j++) {
        int pos=c.outside[j];
        dual[pos]=U(1)<<j;
        for(int i=0;i<c.k;i++) if((col[pos]>>i)&1)
            dual[c.base[i]]|=U(1)<<j;
    }
    check_all_ranks(c.b,primal,c.k);
    check_all_ranks(full^c.b,dual,p-c.k);
}
void write_le(ofstream &out,U x,int bytes) {
    for(int j=0;j<bytes;j++,x>>=8) out.put(char(x&255));
}

int main(int argc,char **argv) {
    require(argc==3);
    p=atoi(argv[1]); halfp=p/2; full=(U(1)<<p)-1;
    for(int k=1;k<=halfp;k++) {
        for(int i=1;i<p;i++) if(k*i%p==1) invk[k]=i;
        require(invk[k]!=0);
    }
    for(int a=1;a<p;a++) for(int j=0;j<6;j++) for(int m=1;m<256;m++) {
        int i=8*j+__builtin_ctz(unsigned(m));
        mul[a][j][m]=mul[a][j][m&(m-1)];
        if(i<p) mul[a][j][m]|=U(1)<<((a*i)%p);
    }
    for(int mode=0;mode<2;mode++) for(int i=1;i<=(mode?4:7);i++) {
        int m=mode?2*i:i;
        generated=0; enumerate(0,m,0,0,mode!=0);
        require(generated*p==binom(p,m));
    }
    vector<U> all(reps.begin(),reps.end());
    sort(all.begin(),all.end());
    int hist[22]={},far[22]={};
    for(U b:all) {
        int k=pc(b),dmin=k;
        U h=0;
        for(int t=1;t<p;t++) {
            int d=pc(rot(b,t)&~b);
            dmin=min(dmin,d); h+=U(1)<<(k-d);
        }
        require(3*h>(U(2)<<k) && h==scaledH(b));
        require(k<=7 || dmin<=4);
        hist[k]++; far[k]+=(dmin>=5);
    }
    cout<<"p="<<p<<" survivors="<<all.size()
        <<" histogram(k:survivors:min_distance_at_least_5)=";
    for(int k=1;k<=halfp;k++) cout<<" "<<k<<":"<<hist[k]<<":"<<far[k];
    cout<<endl;
    ofstream out(argv[2],ios::binary);
    require(out.good());
    int certified=0, misses=0, maxtry=0, firsttry=0;
    U totaltries=0,example=0;
    Labels sample{};
    for(U b:all) {
        Case c(b);
        RNG rng{b^(U(p)<<56)};
        Labels col{};
        int attempt=1;
        for(;attempt<=64;attempt++) if(c.construct(rng,col)) break;
        totaltries+=min(attempt,64);
        if(attempt>64) {
            misses++;
            cout<<"unresolved "<<p<<" "<<b<<endl;
            continue;
        }
        verify(c,col);
        write_le(out,b,8);
        for(int i=0;i<p;i++) write_le(out,col[i],4);
        certified++; firsttry+=(attempt==1);
        if(attempt>maxtry || (attempt==maxtry && c.k>pc(example))) {
            example=b; maxtry=attempt; sample=col;
        }
    }
    out.close(); require(!out.fail());
    cout<<"p="<<p<<" certified="<<certified<<" unresolved="<<misses
        <<" translate_ranks_per_side="<<U(p)*certified
        <<" first_try="<<firsttry<<" total_tries="<<totaltries
        <<" max_successful_try="<<maxtry<<endl;
    if(example) {
        cout<<"example p="<<p<<" B=";
        for(int i=0;i<p;i++) if((example>>i)&1) cout<<i<<",";
        cout<<" H="<<scaledH(example)<<"/"<<(U(1)<<pc(example))
            <<" star="<<(U(1)<<(p-pc(example)))<<" columns=";
        for(int i=0;i<p;i++) cout<<sample[i]<<",";
        cout<<endl;
    }
}
"""

def total_classes(p):
    def order(a):
        u, d = a, 1
        while u != 1:
            u, d = u*a % p, d+1
        return d
    burnside = (1 << p) + 2*(p-1) + p*sum(
        1 << (1+(p-1)//order(a)) for a in range(2, p))
    n, rem = divmod(burnside, 2*p*(p-1))
    assert not rem
    return n

cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("No C++ compiler available for this kernel; use a NumPy kernel next.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = pathlib.Path(td) / "rank_census"
        subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++",
                        "-", "-o", str(exe)], input=src, text=True, check=True)
        for p in (41, 43):
            print("affine/complement classes:", p, total_classes(p), flush=True)
            out = pathlib.Path(td) / f"cert{p}.bin"
            subprocess.run([str(exe), str(p), str(out)], check=True)
            assert out.stat().st_size % (8+4*p) == 0
            with out.open("rb") as f:
                print("certificate corpus SHA-256:", p,
                      hashlib.file_digest(f, "sha256").hexdigest(), flush=True)
```
