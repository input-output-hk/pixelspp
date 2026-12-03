CC ?= gcc
AR ?= ar
NM ?= nm

CARGO_HOME_EFF := $(or $(CARGO_HOME),$(HOME)/.cargo)
AUTO_BLST_SRC := $(firstword $(wildcard $(CARGO_HOME_EFF)/registry/src/*/blst-0.3.17/blst))
BLST_SRC_DIR ?= $(or $(BLST_ROOT),$(AUTO_BLST_SRC))
FALLBACK_VENDOR_BLST := ../../pixelspp_ffi/vendor_blst
BLST_H_PIN := ea96fc2ae42c247e91c28a05da443fa70982696947db939506b197d18e0a60b4

VENDOR_DIR := vendor_blst
VENDOR_INC := $(VENDOR_DIR)/include
BLST_LIB := $(VENDOR_DIR)/libblst_pub.a

BUILD_DIR := build
MCW_DIR := ../cmd/pixelspp-mcw
MCW_BIN := $(MCW_DIR)/pixelspp-mcw
MCW_MAP := $(MCW_DIR)/pixelspp-mcw.map

COMMON_CFLAGS := -std=c11 -O2 -Wall -Wextra -Werror -fstack-protector-strong -D_FORTIFY_SOURCE=2 -ffunction-sections -fdata-sections -fvisibility=hidden
BLST_CFLAGS := -O2 -mno-avx -fno-builtin -Wno-unused-function -D__ADX__ -ffunction-sections -fdata-sections -fvisibility=hidden

FORBIDDEN_REGEX := (blst_keygen|blst_sk_to_pk|blst_sign_|blst_sk_|blst_derive_|blst_fp12_inverse|pxp_custody|pxp_sign|custody|mlock|munlock|madvise|secret|arena|provider|nonce|keygen|sign_pk)
FORBIDDEN_PROD_POOL_REGEX := (pxmt_ffi_terminate_pid|pxmt_pool_force_next_batch_id_for_test)

FAULT_MODES := stale future dup misassign oob badverdict badmagic trunc slow die

.PHONY: all blst mcw nm-audit nm-negative-control fault-workers suite clean

all: blst mcw nm-audit fault-workers

$(VENDOR_DIR) $(VENDOR_INC) $(BUILD_DIR) $(MCW_DIR):
	mkdir -p $@

blst: $(BLST_LIB)

$(BLST_LIB): | $(VENDOR_DIR) $(VENDOR_INC) $(BUILD_DIR)
	@if [ -n "$(BLST_SRC_DIR)" ] && [ -f "$(BLST_SRC_DIR)/bindings/blst.h" ]; then \
	  actual="$$(sha256sum "$(BLST_SRC_DIR)/bindings/blst.h" | awk '{print $$1}')"; \
	  if [ "$$actual" != "$(BLST_H_PIN)" ]; then \
	    echo "FAIL: blst.h SHA-256 mismatch: $$actual != $(BLST_H_PIN)" >&2; exit 1; \
	  fi; \
	  cp "$(BLST_SRC_DIR)/bindings/blst.h" "$(VENDOR_INC)/blst.h"; \
	  cp "$(BLST_SRC_DIR)/bindings/blst_aux.h" "$(VENDOR_INC)/blst_aux.h"; \
	  $(CC) $(BLST_CFLAGS) -c "$(BLST_SRC_DIR)/src/server.c" -o "$(BUILD_DIR)/blst_server.o"; \
	  $(CC) $(BLST_CFLAGS) -c "$(BLST_SRC_DIR)/build/assembly.S" -o "$(BUILD_DIR)/blst_asm.o"; \
	  rm -f vendor_blst/libblst_pub.a; \
	  $(AR) rcs "$(BLST_LIB)" "$(BUILD_DIR)/blst_server.o" "$(BUILD_DIR)/blst_asm.o"; \
	elif [ -f "$(FALLBACK_VENDOR_BLST)/include/blst.h" ] && [ -f "$(FALLBACK_VENDOR_BLST)/libblst.a" ]; then \
	  actual="$$(sha256sum "$(FALLBACK_VENDOR_BLST)/include/blst.h" | awk '{print $$1}')"; \
	  if [ "$$actual" != "$(BLST_H_PIN)" ]; then \
	    echo "FAIL: vendored blst.h SHA-256 mismatch: $$actual != $(BLST_H_PIN)" >&2; exit 1; \
	  fi; \
	  cp "$(FALLBACK_VENDOR_BLST)/include/blst.h" "$(VENDOR_INC)/blst.h"; \
	  cp "$(FALLBACK_VENDOR_BLST)/include/blst_aux.h" "$(VENDOR_INC)/blst_aux.h"; \
	  cp "$(FALLBACK_VENDOR_BLST)/libblst.a" "$(BLST_LIB)"; \
	else \
	  echo "FAIL: blst 0.3.17 not found; set BLST_SRC_DIR or vendor blst in $(FALLBACK_VENDOR_BLST)" >&2; exit 1; \
	fi

$(BUILD_DIR)/pxmt_sha256.o: pxmt_sha256.c pxmt_sha256.h | $(BUILD_DIR)
	$(CC) $(COMMON_CFLAGS) -c pxmt_sha256.c -o $@

$(BUILD_DIR)/pxmt_verify.o: pxmt_verify.c pxmt_verify.h pxmt_sha256.h $(BLST_LIB) | $(BUILD_DIR)
	$(CC) $(COMMON_CFLAGS) -I$(VENDOR_INC) -c pxmt_verify.c -o $@

$(BUILD_DIR)/pxmt_mcw_main.o: pxmt_mcw_main.c pxmt_verify.h | $(BUILD_DIR)
	$(CC) $(COMMON_CFLAGS) -c pxmt_mcw_main.c -o $@

$(BUILD_DIR)/pxmt_pool.o: pxmt_pool.c pxmt_pool.h pxmt_verify.h pxmt_sha256.h | $(BUILD_DIR)
	$(CC) $(COMMON_CFLAGS) -c pxmt_pool.c -o $@

mcw: $(MCW_BIN)

$(MCW_BIN): $(BUILD_DIR)/pxmt_mcw_main.o $(BUILD_DIR)/pxmt_verify.o $(BUILD_DIR)/pxmt_sha256.o $(BLST_LIB) | $(MCW_DIR)
	$(CC) -O2 -Wl,--gc-sections -Wl,-Map=$(MCW_MAP) \
	  $(BUILD_DIR)/pxmt_mcw_main.o $(BUILD_DIR)/pxmt_verify.o $(BUILD_DIR)/pxmt_sha256.o $(BLST_LIB) \
	  -o $(MCW_BIN)

nm-audit: $(MCW_BIN) $(BUILD_DIR)/pxmt_pool.o
	@$(NM) -a "$(MCW_BIN)" > "$(BUILD_DIR)/pixelspp-mcw.nm.txt"
	@if grep -Ei '$(FORBIDDEN_REGEX)' "$(BUILD_DIR)/pixelspp-mcw.nm.txt"; then \
	  echo "FAIL: Forbidden secret/custody/sign/keygen symbol found in $(MCW_BIN)!" >&2; exit 1; \
	fi
	@for obj in "$(BUILD_DIR)/pxmt_mcw_main.o" "$(BUILD_DIR)/pxmt_verify.o" "$(BUILD_DIR)/pxmt_sha256.o" "$(BUILD_DIR)/pxmt_pool.o"; do \
	  if $(NM) -a "$$obj" | grep -Ei '$(FORBIDDEN_REGEX)'; then \
	    echo "FAIL: Forbidden symbol found in $$obj!" >&2; exit 1; \
	  fi; \
	done
	@if $(NM) -a "$(BUILD_DIR)/pxmt_pool.o" | grep -E '$(FORBIDDEN_PROD_POOL_REGEX)'; then \
	  echo "FAIL: Test hook symbol leaked into production pxmt_pool.o!" >&2; exit 1; \
	fi
	@echo "PASS: nm -a zero-secret-symbol gate clean on $(MCW_BIN) and all verification objects (0 forbidden symbols)"

nm-negative-control: $(BLST_LIB) | $(BUILD_DIR)
	@printf '#include "blst.h"\nint main(void){blst_p1 s;blst_p1 h;blst_scalar k={0};blst_sign_pk_in_g2(&s,&h,&k);return (int)s.x.l[0];}\n' > "$(BUILD_DIR)/mutant_sign.c"
	@$(CC) -O2 -I$(VENDOR_INC) "$(BUILD_DIR)/mutant_sign.c" "$(BLST_LIB)" -Wl,--gc-sections -o "$(BUILD_DIR)/mutant_sign"
	@if $(NM) -a "$(BUILD_DIR)/mutant_sign" | grep -Eiq '$(FORBIDDEN_REGEX)'; then \
	  echo "PASS: nm -a negative control caught accidental blst_sign_pk_in_g2 symbol"; \
	  rm -f build/mutant_sign.c build/mutant_sign; \
	else \
	  rm -f build/mutant_sign.c build/mutant_sign; \
	  echo "FAIL: nm -a negative control MISSED accidental signing symbol!" >&2; exit 1; \
	fi

fault-workers: $(BUILD_DIR)/pxmt-fault-worker

$(BUILD_DIR)/pxmt-fault-worker: pxmt_fault_worker.c | $(BUILD_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror pxmt_fault_worker.c -o $@
	@for m in $(FAULT_MODES); do \
	  ln -f $@ "$(BUILD_DIR)/pxmt-fault-$$m"; \
	done

suite: $(BUILD_DIR)/test_pxmt_suite

$(BUILD_DIR)/pxmt_pool_test.o: pxmt_pool.c pxmt_pool.h pxmt_verify.h pxmt_sha256.h | $(BUILD_DIR)
	$(CC) $(COMMON_CFLAGS) -DPXMT_TEST_HOOKS=1 -c pxmt_pool.c -o $@

$(BUILD_DIR)/test_pxmt_suite: test_pxmt_suite.c $(BUILD_DIR)/pxmt_pool_test.o $(BUILD_DIR)/pxmt_verify.o $(BUILD_DIR)/pxmt_sha256.o $(BLST_LIB) | $(BUILD_DIR)
	$(CC) -std=c11 -O2 -Wall -Wextra -Werror -fstack-protector-strong -D_FORTIFY_SOURCE=2 -DPXMT_TEST_HOOKS=1 -I$(VENDOR_INC) \
	  test_pxmt_suite.c $(BUILD_DIR)/pxmt_pool_test.o $(BUILD_DIR)/pxmt_verify.o $(BUILD_DIR)/pxmt_sha256.o $(BLST_LIB) \
	  -Wl,--gc-sections -o $@

clean:
	rm -rf build vendor_blst ../cmd/pixelspp-mcw/pixelspp-mcw ../cmd/pixelspp-mcw/pixelspp-mcw.map
