```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;

U mask(int k) { return (U(1) << k) - 1; }
U gray(U r) { return r ^ (r >> 1); }
U rankof(U x) {
    x ^= x >> 1; x ^= x >> 2; x ^= x >> 4;
    x ^= x >> 8; x ^= x >> 16; x ^= x >> 32;
    return x;
}
U rot(U x, int n) { return ((x << 1) & mask(n)) | (x >> (n-1)); }
string bits(U x, int n) {
    string s;
    for (int i=n-1; i>=0; --i) s += char('0' + ((x >> i) & 1));
    return s;
}
bool minimum(U r, int n, bool primitive) {
    U x=gray(r);
    for (int i=1; i<n; ++i) {
        x=rot(x,n);
        U t=rankof(x);
        if (t<r || (primitive && t==r)) return false;
    }
    return true;
}

// Does an n-bit necklace minimum have the k-bit rank prefix h?
bool feasible(int n, int k, U h) {
    U w=gray(h), edges[64], safe=1;
    int go[64][2], fail[65];
    fail[0]=0;
    for (int j=0; j<k; ++j) {
        int b=(w >> (k-1-j)) & 1, digit=(h >> (k-1-j)) & 1;
        // States are longest proper prefixes of w matching the text suffix.
        // Reject exactly when any suffix has become strictly smaller than w.
        int f=j ? go[fail[j]][b] : 0;
        if (f<0) return false;  // w itself contains a forbidden factor
        fail[j+1]=f;
        int match=(j+1==k ? f : j+1);
        int other=digit ? -1 : (j ? go[fail[j]][1-b] : 0);
        go[j][b]=match;
        go[j][1-b]=other;
        edges[j]=U(1)<<match;
        if (other>=0) edges[j] |= U(1)<<other;

        // From state j, can the forced closing copy of w be read?
        // The outstanding starts have lengths j, fail[j], fail[fail[j]], ...
        if (j && ((safe >> fail[j]) & 1)) {
            U low=mask(k-j);
            U continuation=(h >> j) ^ (((h >> (k-j)) & 1) ? low : 0);
            if (continuation >= (h & low)) safe |= U(1)<<j;
        }
    }
    // Read w, then n-k freely chosen bits, then w across the cyclic seam.
    U cur=U(1)<<fail[k];
    bool pad0=edges[0]&1;
    for (int i=0; i<n-k; ++i) {
        if ((cur&1) && pad0) return true;
        U next=0;
        for (U z=cur; z; z &= z-1) next |= edges[__builtin_ctzll(z)];
        if (next==cur) break;
        cur=next;
    }
    return (cur & safe)!=0;
}

void check_small() {
    U checks=0;
    for (int n=1; n<=13; ++n) {
        vector<char> occupied(U(1)<<(n+1),0);
        for (U r=0; r<=mask(n); ++r) if (minimum(r,n,false))
            for (int k=1; k<=n; ++k)
                occupied[(U(1)<<k) + (r>>(n-k))]=1;
        for (int k=1; k<=n; ++k) for (U h=0; h<=mask(k); ++h) {
            if (feasible(n,k,h)!=bool(occupied[(U(1)<<k)+h])) {
                cerr<<"FEASIBILITY ERROR n,k,h "<<n<<" "<<k<<" "<<h<<endl;
                exit(2);
            }
            ++checks;
        }
    }
    cout<<"brute-force prefix comparisons "<<checks<<" all passed"<<endl;
}

int ties(U x,int n) {
    string s=bits(x,n);
    int mx=0,count=0;
    for (int i=0;i<n;++i) if (s[i]=='0' && s[(i+n-1)%n]=='1') {
        int j=1;
        while (s[(i+j)%n]=='0') ++j;
        if (j>mx) { mx=j; count=0; }
        if (j==mx) ++count;
    }
    return count;
}

struct Root { int p; U r; int tu,tv; };

U extreme(int n,int k,U h,int preferred) {
    while (k<n) {
        ++k;
        h=2*h+preferred;
        if (!feasible(n,k,h)) h ^= 1;
    }
    if (!minimum(h,n,true)) { cerr<<"endpoint not primitive minimum"<<endl; exit(3); }
    return h;
}

void exclusion(int n,int start,U endpoint,int preferred) {
    for (int k=start+1;k<=n;++k) {
        U h=endpoint>>(n-k);
        if (int(h&1)!=preferred) {
            if (feasible(n,k,h^1)) { cerr<<"bad exclusion"<<endl; exit(4); }
            cout<<" ("<<k<<","<<(h^1)<<")";
        }
    }
}

void sample(const char* label,int n,const Root& q,U a,U b) {
    U c=(q.r+1)<<(n-q.p);
    cout<<label<<" n="<<n<<" p="<<q.p<<" r="<<q.r
        <<" ties(u,v)="<<q.tu<<","<<q.tv<<" C="<<c<<" a="<<a<<" b="<<b
        <<" interior="<<(b-a-1)<<" words="<<bits(gray(a),n)<<","<<bits(gray(b),n)<<endl;
}

int main() {
    check_small();
    vector<Root> roots;
    for (int p=2;p<=20;++p) {
        size_t before=roots.size();
        for (U r=1;r+1<=mask(p);r+=4)
            if (minimum(r,p,true) && minimum(r+1,p,true))
                roots.push_back({p,r,ties(gray(r),p),ties(gray(r+1),p)});
        cout<<"p="<<p<<" roots="<<roots.size()-before<<"\n";
    }
    stable_sort(roots.begin(),roots.end(),[](const Root& a,const Root& b) {
        return max(a.tu,a.tv)>max(b.tu,b.tv);
    });
    cout<<"total roots="<<roots.size()<<endl;
    for (int n : {47,53,59}) {
        array<U,4> occ{}, tied{};
        U fbL=0,fbR=0,miss=0,unitgap=0,mx=0,mt=0,lo=~U(0);
        Root biggest{},biggestT{};
        U ba=0,bb=0,ta=0,tb=0;
        for (const Root& q:roots) {
            int k=q.p-1;
            U l=q.r>>1, h=(q.r+1)>>1, c=(q.r+1)<<(n-q.p);
            // The actual trie children have length p-1, not p.
            bool L=feasible(n,k,l), R=feasible(n,k,h);
            ++occ[int(L)+2*int(R)];
            if (!L || !R) continue;
            U a=extreme(n,k,l,1), b=extreme(n,k,h,0);
            ++tied[int(q.tu>1)+2*int(q.tv>1)];
            fbL += (a>>(n-q.p))!=q.r;
            fbR += (b>>(n-q.p))!=q.r+1;
            U gap=b-a;
            lo=min(lo,gap);
            unitgap += gap==1;
            if (gap>mx) { mx=gap; biggest=q; ba=a; bb=b; }
            if (max(q.tu,q.tv)>1 && gap>mt) { mt=gap; biggestT=q; ta=a; tb=b; }
            if (b!=2*c-1-a) {
                ++miss;
                sample("MISS",n,q,a,b);
                U x=gray(a),y=gray(b);
                cout<<"left rotation ranks:";
                for (int j=0;j<n;++j,x=rot(x,n)) cout<<" "<<rankof(x);
                cout<<"\nright rotation ranks:";
                for (int j=0;j<n;++j,y=rot(y,n)) cout<<" "<<rankof(y);
                cout<<"\nrelative distances:";
                for (int j=0;j<n;++j,y=rot(y,n)) cout<<" "<<__builtin_popcountll(x^y);
                cout<<"\nempty rank prefixes (length,value) partitioning open gap:";
                exclusion(n,k,a,1); exclusion(n,k,b,0);
                cout<<endl;
            } else if (__builtin_popcountll(gray(a)^gray(b))!=1) {
                cerr<<"reflection check inconsistent"<<endl; return 5;
            }
        }
        cout<<"n="<<n<<" occupancy[neither,left-only,right-only,both]=";
        for (U t:occ) cout<<" "<<t;
        cout<<" tied-longest[neither,u-only,v-only,both]=";
        for (U t:tied) cout<<" "<<t;
        cout<<" anchor-prefix fallback L,R="<<fbL<<","<<fbR<<" misses="<<miss
            <<" unit_rank_gaps="<<unitgap<<" rank_gap_range="<<lo<<".."<<mx<<endl;
        if (mx) sample("largest",n,biggest,ba,bb);
        if (mt) sample("largest tied",n,biggestT,ta,tb);
    }
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No native C++ compiler; use a Python implementation next turn.")
else:
    with tempfile.TemporaryDirectory() as d:
        exe = str(Path(d) / "cuts")
        subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        subprocess.run([exe], check=True)
```
