// Factor-by-factor check of a word. No imports or dictionaries from other programs.
// Based on the short-border recurrence of Rytter--Shur (TCS 571, 2015), Lemma 2.2.
// This is not a verbatim transcription of their pseudocode: a prospective border
// s+1 must satisfy 2*(s+1)<i so that the middle block is nonempty.
// Each suffix is scanned: every factor's Zimin type is computed with exact chars.
// Self-tests compare every computed type with exhaustive short-border recursion,
// which follows directly from Z_(k+1)=Z_k x Z_k with a nonempty middle.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

struct Result { int max_type=0, start=-1, length=0; uint64_t factors=0; };
Result check(const std::string& w, bool crosscheck=false) {
    Result result;
    const int n=static_cast<int>(w.size());
    std::vector<int> border(n+1), type(n+1), direct(n+1);
    for(int offset=0;offset<n;++offset) {
        const int m=n-offset;
        border[0]=-1; border[1]=0;
        type[0]=0; type[1]=1; direct[0]=0; direct[1]=1;
        int t=0,s=0;
        ++result.factors;
        if(result.max_type<1) {result.max_type=1;result.start=offset;result.length=1;}
        for(int i=2;i<=m;++i) {
            while(t>=0 && w[offset+t]!=w[offset+i-1]) t=border[t];
            border[i]=++t;
            while(s>=0 && (2*(s+1)>=i || w[offset+s]!=w[offset+i-1])) s=border[s];
            ++s;
            type[i]=1+type[s];
            if(crosscheck) {
                int best=1;
                for(int k=1;2*k<i;++k) {
                    bool equal=true;
                    for(int j=0;j<k;++j) if(w[offset+j]!=w[offset+i-k+j]) {equal=false;break;}
                    if(equal) best=std::max(best,1+direct[k]);
                }
                direct[i]=best;
                if(best!=type[i]) throw std::runtime_error("type mismatch at factor "+std::to_string(offset)+","+std::to_string(i));
            }
            ++result.factors;
            if(type[i]>result.max_type) {result.max_type=type[i];result.start=offset;result.length=i;}
        }
    }
    if(result.factors!=uint64_t(n)*(n+1)/2) throw std::runtime_error("incomplete factor scan");
    return result;
}
int self_test() {
    uint64_t words=0,factors=0;
    for(int n=0;n<=16;++n) for(uint32_t bits=0;bits<(1u<<n);++bits) {
        std::string w(n,'0');for(int i=0;i<n;++i) if(bits&(1u<<i))w[i]='1';
        auto r=check(w,true);++words;factors+=r.factors;
    }
    std::mt19937 rng(20261018);
    for(int k=0;k<400;++k) {
        std::string w(17+rng()%64,'0');for(char&c:w)c='0'+rng()%2;
        auto r=check(w,true);++words;factors+=r.factors;
    }
    if(check(std::string(14,'0'),true).max_type!=3 || check(std::string(15,'0'),true).max_type!=4)
        throw std::runtime_error("unary 14/15 regression");
    if(check("0102010",true).max_type!=3) throw std::runtime_error("literal Z3");
    std::cout<<"SELFTEST PASS words="<<words<<" factors="<<factors<<"\n";
    return 0;
}
int main(int argc,char**argv) {
    try {
        if(argc==2 && std::string(argv[1])=="--self-test")return self_test();
        if(argc<2) throw std::runtime_error("usage: independent_zimin WORDFILE... | --self-test");
        bool any_bad=false;
        for(int i=1;i<argc;++i) {
            std::ifstream f(argv[i]); if(!f)throw std::runtime_error("cannot open input");
            std::string w,line;std::getline(f,w);
            if(w.empty() || w.find_first_not_of("01")!=std::string::npos)throw std::runtime_error("invalid first line");
            while(std::getline(f,line)) if(!line.empty() && line[0]!='#')throw std::runtime_error("invalid extra line");
            auto r=check(w);
            const bool good=r.max_type<4;any_bad|=!good;
            std::cout<<"{\"file\":\""<<argv[i]<<"\",\"length\":"<<w.size()<<",\"factors_checked\":"<<r.factors
                     <<",\"max_zimin_type\":"<<r.max_type<<",\"max_start_0based\":"<<r.start<<",\"max_length\":"<<r.length
                     <<",\"Z4_free\":"<<(good?"true":"false")<<"}"<<std::endl;
        }
        return any_bad?2:0;
    }catch(const std::exception&e){std::cerr<<"FAIL "<<e.what()<<"\n";return 3;}
}
