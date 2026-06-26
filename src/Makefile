
CXX  = g++ -std=c++11
DIR  = /usr/local

all: sdp checker

sdp: sdp.o
	$(CXX) -I$(DIR)/include -c sdp.cpp
	$(CXX) -L$(DIR)/lib -o sdp sdp.o


checker: checker.cc
	$(CXX) checker.cc -o checker

clean:
	rm -f *.o sdp checker





