```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import base64, hashlib, shutil, struct, subprocess, time, zlib

# Regenerate and filter in one process. Use "histogram", not std::count.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using L=uint64_t;
using U=uint32_t;
using I=int64_t;
using H=array<int,7>;
using D=array<int,105>;

namespace rows {
constexpr U ONE=1u<<28;
int rot(int v,int d){return ((v<<d)|(v>>(14-d)))&16383;}
int mn7[15][15],mn14[15][15],pure7[8][8],ord[15][15];
void init(){
    for(auto& r:mn7) fill_n(r,15,99);
    for(auto& r:mn14) fill_n(r,15,99);
    for(auto& r:pure7) fill_n(r,8,99);
    for(int mask=0;mask<16384;++mask){
        int c=__builtin_popcount(mask),d[15]={1};
        for(int x=0;x<14;++x) if(mask>>x&1)
            for(int k=c;k>0;--k) d[k]|=rot(d[k-1],x);
        for(int k=0;k<=c;++k){
            int a=__builtin_popcount(d[k])-1;
            int b=__builtin_popcount((d[k]|(d[k]>>7))&127)-1;
            mn7[c][k]=min(mn7[c][k],b);
            mn14[c][k]=min(mn14[c][k],a);
            if(!(mask&0x1555)||!(mask&0x2aaa))
                pure7[c][k]=min(pure7[c][k],b);
        }
    }
    for(int c=1;c<=14;++c){
        for(int k=0;k<=c;++k) ord[c][k]=k;
        stable_sort(ord[c],ord[c]+c+1,[c](int a,int b){return abs(c-2*a)<abs(c-2*b);});
    }
}
struct Row{int c,y;};
Row row[14];
int n,suffix[15][15],dense,pure,frozen;
U basis[28];
bool impose(U eq){
    while(eq&(ONE-1)){
        int j=__builtin_ctz(eq);
        if(!basis[j]){basis[j]=eq; return true;}
        eq^=basis[j];
    }
    return eq==0;
}
int walk(int i,int rem,int target,int a,int b,int p,int part,U form){
    if(i==n){
        assert(rem==0 && target==0);
        // Kneser excludes stabilizer indices 7 and 14; alternatively the
        // known parity-pure rows alone supply a whole horizontal parity coset.
        if(!((a>=6 && b>=13)||p>=6)) return 0;
        if(part&dense) return 1;
        int fresh=part&~pure;
        pure|=part;
        while(fresh){
            int j=__builtin_ctz(fresh); fresh&=fresh-1;
            if(!impose((1u<<(14+j))|(U(row[j].c%2)<<j))) return 2;
        }
        // The only proper sumset still possible is the odd parity coset.
        return impose(form|ONE)?0:2;
    }
    int c=row[i].c, y=row[i].y;
    bool fixed=frozen>>i&1;
    for(int t=0;t<=c;++t){
        int k=ord[c][t];
        if(k>rem) continue;
        int v=(target+196-k*y)%14;
        if(!(suffix[i+1][rem-k]>>v&1)) continue;
        bool partial=k>0 && k<c;
        U f=form;
        if(k==c) f|=1u<<(14+i);
        else if(k&1) f|=1u<<i;
        int pa=fixed?pure7[c][k]:0;
        int ans=walk(i+1,rem-k,v,a+(fixed?pa:mn7[c][k]),
                     b+(fixed?pa:mn14[c][k]),p+pa,part|(int(partial)<<i),f);
        if(ans) return ans;
    }
    return 0;
}
int solve(L code){
    n=0;
    for(int y=0;y<14;++y){
        int c=(code>>(4*(y%7+7*(y%2))))&15;
        if(c) row[n++]={c,y};
    }
    sort(row,row+n,[](Row a,Row b){return a.c!=b.c?a.c>b.c:a.y<b.y;});
    fill_n(suffix[n],15,0); suffix[n][0]=1;
    dense=pure=0;
    fill_n(basis,28,0);
    for(int i=n-1;i>=0;--i){
        int c=row[i].c,y=row[i].y;
        if(c>7) dense|=1<<i;
        if(c==1){pure|=1<<i; impose((1u<<i)|(1u<<(14+i)));}
        for(int j=0;j<=14;++j){
            int v=0;
            for(int k=0;k<=min(j,c);++k) v|=rot(suffix[i+1][j-k],k*y%14);
            suffix[i][j]=v;
        }
    }
    do {
        frozen=pure;
        int ans=walk(0,14,0,0,0,0,0,0);
        if(ans) return ans;
    } while(frozen!=pure);
    return 0;
}
}

constexpr int T=77558760;
int ch[30][30],p2[30],bd[15];
H h;
vector<H> aff,stab;
struct Node { D d; L odds; };
using Groups=map<pair<int,int>,vector<Node>>;
int dot(const D& a,const D& b){
    int q=0;
    for(int i=0;i<105;++i) q+=a[i]*b[i];
    return q;
}
D rev(const D& a){
    D b;
    for(int k=0;k<=14;++k) for(int r=0;r<7;++r)
        b[7*k+r]=a[7*(14-k)+(7-r)%7];
    return b;
}
D table(const vector<int>& bins){
    D a={}; a[0]=1;
    for(int r:bins) for(int j=0;j<h[r];++j)
        for(int k=14;k>0;--k) for(int t=0;t<7;++t)
            a[7*k+t]+=a[7*(k-1)+(t+7-r)%7];
    return a;
}
D flip(const D& a,int r){
    D b; copy_n(a.begin(),7,b.begin());
    for(int k=1;k<=14;++k) for(int t=0;t<7;++t){
        int i=7*k+t,j=7*(k-1)+(t+7-r)%7;
        b[i]=a[i]-a[j]-b[j];
    }
    return b;
}
void branch(const vector<int>& bins,int i,int o,int m,L bits,D a,bool reverse,Groups& g){
    if(i==(int)bins.size()){
        g[{o,m}].push_back({reverse?rev(a):a,bits}); return;
    }
    int r=bins[i],c=h[r],hi=min({14,c,14-o}),lo=max(0,c-14);
    for(int j=0;j<=hi;++j){
        if(j>=lo) branch(bins,i+1,o+j,m+min(j,c-j),bits|(L(j)<<(4*r)),a,reverse,g);
        if(j<hi) a=flip(a,r);
    }
}
L perm(L b,const H& p){
    L u=0;
    for(int i=0;i<7;++i) u|=((b>>(4*p[i]))&15)<<(4*i);
    return u;
}
ofstream out;
I n7=0,nneg=0,nzero=0,histogram[15][3]={};
void profile(){
    stab.clear();
    for(const H& p:aff){
        H hh;
        for(int i=0;i<7;++i) hh[i]=h[p[i]];
        if(hh>h) return;
        if(hh==h) stab.push_back(p);
    }
    ++n7;
    int mask=0;
    for(int r=0;r<7;++r) if(h[r]) mask|=1<<r;
    int bestmask=0,balance=1000000000;
    for(int a=mask;a;a=(a-1)&mask){
        int w[2]={1,1};
        for(int r=0;r<7;++r) if(h[r])
            w[(a>>r)&1]*=min(h[r],14)-max(h[r]-14,0)+1;
        if(max(w[0],w[1])<balance){balance=max(w[0],w[1]); bestmask=a;}
    }
    vector<int> bins[2];
    for(int r=0;r<7;++r) if(h[r]) bins[(bestmask>>r)&1].push_back(r);
    Groups g[2];
    D d0=table(bins[0]),d1=table(bins[1]);
    int p7=dot(d0,rev(d1));
    branch(bins[0],0,0,0,0,d0,false,g[0]);
    branch(bins[1],0,0,0,0,d1,true,g[1]);
    for(auto& [key0,v0]:g[0]) for(auto& [key1,v1]:g[1]){
        int o=key0.first+key1.first,m=key0.second+key1.second;
        if(o>14) continue;
        I base=T+4LL*p7-3LL*p2[o];
        if(base-12LL*bd[m]>0) continue;
        for(auto& l:v0) for(auto& r:v1){
            I score=base+12LL*dot(l.d,r.d);
            if(score>0) continue;
            L odds=l.odds|r.odds;
            bool canonical=true;
            if(stab.size()>1) for(const H& p:stab)
                if(perm(odds,p)>odds){canonical=false;break;}
            if(!canonical) continue;
            if(score<0) ++nneg; else ++nzero;
            L code=odds<<28;
            for(int t=0;t<7;++t) code|=L(h[t]-((odds>>(4*t))&15))<<(4*t);
            int ans=rows::solve(code);
            ++histogram[rows::row[0].c][ans];
            if(!ans) out.write((char*)&code,8);
        }
    }
}
void tails(int i,int rem){
    if(i==7){if(!rem) profile();return;}
    int cap=i==1?h[0]:h[1];
    for(int c=min(cap,rem);c>=0 && rem-c<=(6-i)*(i==1?c:cap);--c){
        h[i]=c; tails(i+1,rem-c);
    }
}
int main(int argc,char** argv){
    rows::init();
    out.open(argv[1],ios::binary);
    if(!out) return 2;
    for(int a=0;a<7;++a) for(int b=1;b<7;++b){
        H p; for(int i=0;i<7;++i) p[i]=(a+b*i)%7; aff.push_back(p);
    }
    for(int i=0;i<=29;++i){
        ch[i][0]=1;
        for(int j=1;j<=i;++j) ch[i][j]=ch[i-1][j]+ch[i-1][j-1];
    }
    for(int o=0;o<=29;++o) for(int j=0;j<=14;j+=2)
        p2[o]+=ch[o][j]*ch[29-o][14-j];
    for(int m=0;m<=14;++m) for(int j=0;j<=7;++j)
        bd[m]+=ch[m][j]*ch[29-2*m][14-2*j];
    for(int c=28;c>=5;--c){
        h[0]=c; tails(1,29-c);
        if(c==15||c==10||c==7){
            I left=0; for(auto& r:histogram) left+=r[0];
            cout<<"max mod-7 bin >= "<<c<<": nonpositive "<<nneg+nzero
                <<", remaining "<<left<<endl;
        }
    }
    out.close(); assert(out);
    cout<<"mod-7 orbits "<<n7<<" negative "<<nneg<<" zero "<<nzero<<endl;
    assert(n7==38779 && nneg==1295789 && nzero==2);
    cout<<"largest exact row : survive, impossible partial dense row, inconsistent F2 equations\n";
    for(int c=5;c<=14;++c)
        cout<<c<<": "<<histogram[c][0]<<" "<<histogram[c][1]<<" "<<histogram[c][2]<<"\n";
}
'''
with TemporaryDirectory(dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
    t = time.monotonic()
    subprocess.run([str(w/"s"),str(w/"left")],check=True)
    codes = sorted(z for z, in struct.iter_unpack("=Q",(w/"left").read_bytes()))
    assert len(set(codes))==len(codes)
    def heights(z): return tuple(z>>(4*(y%7+7*(y%2)))&15 for y in range(14))
    print("seconds",round(time.monotonic()-t,1),"remaining",len(codes))
    print("by occupied exact heights:",sorted(Counter(sum(bool(c) for c in heights(z)) for z in codes).items()))
    print("examples:",[heights(z) for z in codes[:5]])
    diffs = bytearray()
    last = 0
    for z in codes:
        v,last = z-last,z
        while v>=128:
            diffs.append(128+(v&127)); v>>=7
        diffs.append(v)
    print("SHA256 of sorted little-endian uint64s:",
          hashlib.sha256(b"".join(struct.pack("<Q",z) for z in codes)).hexdigest())
    packed=base64.b85encode(zlib.compress(diffs,9)).decode()
    print("delta-varint/zlib/base85 length",len(packed))
    if len(packed)<=18000: print(packed)
```
