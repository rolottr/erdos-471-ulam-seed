CXXFLAGS ?= -O3
FLAGS = $(CXXFLAGS) -std=c++20 -Wall -Wextra -Werror
THREADS ?= 1
NATIVE ?= 1

regenerate: proth_ladder/regenerate.cpp proth_ladder/proth.hpp proth_ladder/sha256.hpp proth_ladder/residues.inc
	$(CXX) $(FLAGS) $< -o $@

# Probe the build host each time. Use only the required extensions on a match.
.PHONY: proth_accel replay
proth_accel: scripts/proth_accel.cpp
	@set -e; arch=""; \
	if [ "$(NATIVE)" = 1 ] && printf '%s\n' \
	  '#if !defined(__AVX512F__) || !defined(__AVX512DQ__) || !defined(__AVX512IFMA__) || !defined(__SHA__) || !defined(__SSSE3__)' \
	  '#error use portable implementation' '#endif' | \
	  $(CXX) -march=native -E -x c++ - >/dev/null 2>&1; then \
	  arch="-mavx512f -mavx512dq -mavx512ifma -msha -mssse3"; \
	fi; \
	set -x; $(CXX) $(FLAGS) -pthread -DSIMD_GROUPS=4 $$arch $< -o $@

replay: proth_accel
	./proth_accel --self-test
	./proth_accel --verify-all proth_ladder $(THREADS)
